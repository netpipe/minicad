/* ============================================================================
   MiniCAD — a miniature R14-style 2D CAD in ONE C++ file (Qt 5.12)
   ----------------------------------------------------------------------------
   Commands: LINE CIRCLE ARC PLINE RECT POINT TEXT DIMLINEAR DIMALIGNED
             ERASE MOVE COPY ROTATE SCALE MIRROR OFFSET TRIM EXTEND CHAMFER
             FILLET EXPLODE CHPROP SELECT DIST AREA LIST ID STATUS
             GRID SNAP ORTHO OSNAP LAYER COLOR LINETYPE DIMSCALE PICKSTYLE
             ZOOM PAN VIEW REGEN SCRIPT OPEN SAVE SAVEAS QSAVE NEW
             UNDO REDO GROUP UNGROUP COPYCLIP PASTECLIP PNGOUT SVGOUT
             DELAY HELP QUIT   (+ aliases: L C A PL REC PO T E M CO RO SC MI
             O TR EX CHA F X DI AA LI LA Z P V SCR U G ... )
   Osnap: ENDPOINT MIDPOINT CENTER QUADRANT NODE INTERSECTION NEAREST GRID
   Features: command console w/ history+TAB completion, coordinate entry
             (x,y  @dx,dy  @dist<ang  direct-distance), running osnap markers,
             grips editing, window/crossing selection, groups, named views,
             zoom previous stack, transparent 'ZOOM, .SCR scripting (mouse
             picks can be scripted as coordinates), ASCII DXF R12 read/write,
             PNG/SVG export, clipboard copy/paste, full undo/redo, layers,
             linetypes, ACI colors, dimensions, F2 text window, drafting
             settings dialog, layer manager, seeded demo drawing.
   ----------------------------------------------------------------------------
   BUILD (no moc needed — no Q_OBJECT is used anywhere):
     qmake path:
        printf 'QT += widgets\nCONFIG += c++14\nSOURCES += minicad.cpp\n' > minicad.pro
        qmake && make
     or directly:
        g++ -std=c++14 -fPIC minicad.cpp -o minicad $(pkg-config --cflags --libs Qt5Widgets)
   RUN:  ./minicad [drawing.dxf | script.scr]
   ========================================================================== */
#include <QtWidgets>
#include <cmath>
#include <algorithm>
#include <functional>
Q_DECLARE_METATYPE(std::function<void()>)
static bool _metaReg=[](){ qRegisterMetaType<std::function<void()>>(); return true; }();

#if QT_VERSION >= QT_VERSION_CHECK(5,14,0)
static const Qt::SplitBehavior SkipEmpty = Qt::SkipEmptyParts;
#else
static const QString::SplitBehavior SkipEmpty = QString::SkipEmptyParts;
#endif
static QPoint wheelPos(QWheelEvent* e){
#if QT_VERSION >= QT_VERSION_CHECK(5,14,0)
    return e->position().toPoint();
#else
    return e->pos();
#endif
}
static const double PI = 3.14159265358979323846;
static double rad(double d){ return d*PI/180.0; }
static double deg(double r){ return r*180.0/PI; }
static double normAng(double a){ a = std::fmod(a, 2*PI); if(a < 0) a += 2*PI; return a; }
static double sweepOf(double a0,double a1){ double s = normAng(a1-a0); return s < 1e-12 ? 2*PI : s; }
static double vlen(QPointF p){ return std::sqrt(p.x()*p.x()+p.y()*p.y()); }
static double vdot(QPointF a,QPointF b){ return a.x()*b.x()+a.y()*b.y(); }
static double vcrs(QPointF a,QPointF b){ return a.x()*b.y()-a.y()*b.x(); }
static QPointF vunit(QPointF p){ double l=vlen(p); return l>1e-12 ? p/l : QPointF(0,0); }
static QPointF vperp(QPointF p){ return QPointF(-p.y(),p.x()); }
static QPointF vrot(QPointF p,double a){ double c=std::cos(a),s=std::sin(a); return QPointF(p.x()*c-p.y()*s,p.x()*s+p.y()*c); }
static double distToSeg(QPointF p,QPointF a,QPointF b,QPointF* cp=nullptr,double* tp=nullptr){
    QPointF d=b-a; double L2=vdot(d,d);
    double t = L2>1e-24 ? qBound(0.0, vdot(p-a,d)/L2, 1.0) : 0.0;
    QPointF c=a+d*t; if(cp)*cp=c; if(tp)*tp=t; return vlen(p-c);
}
static bool lineLine(QPointF p,QPointF p2,QPointF q,QPointF q2,double& t,double& u){
    QPointF r=p2-p, s=q2-q; double den=vcrs(r,s);
    if(std::fabs(den)<1e-12) return false;
    t=vcrs(q-p,s)/den; u=vcrs(q-p,r)/den; return true;
}
static int lineCircle(QPointF a,QPointF b,QPointF c,double r,double& t1,double& t2){
    QPointF d=b-a,f=a-c; double A=vdot(d,d); if(A<1e-24) return 0;
    double B=2*vdot(f,d), C=vdot(f,f)-r*r, disc=B*B-4*A*C;
    if(disc<-1e-9) return 0; disc=std::max(0.0,disc); double sq=std::sqrt(disc);
    t1=(-B-sq)/(2*A); t2=(-B+sq)/(2*A); return sq<1e-9?1:2;
}
static int circleCircle(QPointF c1,double r1,QPointF c2,double r2,QPointF& p1,QPointF& p2){
    QPointF d=c2-c1; double dd=vlen(d);
    if(dd<1e-9 || dd>r1+r2+1e-9 || dd<std::fabs(r1-r2)-1e-9) return 0;
    double a=(r1*r1-r2*r2+dd*dd)/(2*dd), h2=r1*r1-a*a;
    QPointF u=d/dd, m=c1+u*a;
    if(h2<=1e-12){ p1=m; return 1; }
    double h=std::sqrt(h2); QPointF v=vperp(u); p1=m+v*h; p2=m-v*h; return 2;
}
static bool arc3p(QPointF p1,QPointF p2,QPointF p3,QPointF& c,double& r,double& a0,double& a1){
    double d=2*(p1.x()*(p2.y()-p3.y())+p2.x()*(p3.y()-p1.y())+p3.x()*(p1.y()-p2.y()));
    if(std::fabs(d)<1e-9) return false;
    double s1=vdot(p1,p1),s2=vdot(p2,p2),s3=vdot(p3,p3);
    double ux=(s1*(p2.y()-p3.y())+s2*(p3.y()-p1.y())+s3*(p1.y()-p2.y()))/d;
    double uy=(s1*(p3.x()-p2.x())+s2*(p1.x()-p3.x())+s3*(p2.x()-p1.x()))/d;
    c=QPointF(ux,uy); r=vlen(p1-c); if(r<1e-9) return false;
    double g1=normAng(std::atan2(p1.y()-c.y(),p1.x()-c.x()));
    double g2=normAng(std::atan2(p2.y()-c.y(),p2.x()-c.x()));
    double g3=normAng(std::atan2(p3.y()-c.y(),p3.x()-c.x()));
    if(normAng(g2-g1)<=normAng(g3-g1)){ a0=g1; a1=g3; } else { a0=g3; a1=g1; }
    return true;
}
static QString fmt(double v){
    if(std::fabs(v)<5e-5) v=0;
    QString s=QString::number(v,'f',4);
    if(s.contains('.')){ while(s.endsWith('0')) s.chop(1); if(s.endsWith('.')) s.chop(1); }
    if(s=="-0") s="0"; return s;
}
static QString fmt2(double v){ QString s=QString::number(v,'f',2);
    if(s.contains('.')){ while(s.endsWith('0')) s.chop(1); if(s.endsWith('.')) s.chop(1);} return s; }
static QString fmtPt(QPointF p){ return fmt(p.x())+","+fmt(p.y()); }
static QStringList tokenize(const QString& s){
    QStringList out; QString cur; bool q=false;
    for(QChar ch:s){
        if(ch=='"'){ q=!q; continue; }
        if(!q && ch.isSpace()){ if(!cur.isEmpty()){ out<<cur; cur.clear(); } }
        else cur+=ch;
    }
    if(!cur.isEmpty()) out<<cur; return out;
}
/* ------------------------------ palette ---------------------------------- */
static QColor aciColor(int i){
    switch(i){
    case 1: return QColor(255,60,60);   case 2: return QColor(255,235,59);
    case 3: return QColor(60,230,90);   case 4: return QColor(60,225,235);
    case 5: return QColor(90,140,255);  case 6: return QColor(255,80,230);
    case 7: return QColor(240,244,248); case 8: return QColor(138,144,152);
    case 9: return QColor(198,204,212); case 30:return QColor(255,150,40);
    default:return QColor(240,244,248);
    }
}
static QString aciName(int i){
    switch(i){ case 1:return"Red";case 2:return"Yellow";case 3:return"Green";case 4:return"Cyan";
    case 5:return"Blue";case 6:return"Magenta";case 7:return"White";case 8:return"Gray";
    case 9:return"LightGray";case 30:return"Orange";case 256:return"ByLayer";default:return QString::number(i);}
}
static QVector<double> ltypePattern(const QString& n){
    QString u=n.toUpper();
    if(u=="DASHED") return {5,3};
    if(u=="CENTER") return {12,3,3,3};
    if(u=="DOTTED") return {1,3};
    return {};
}
static QStringList ltypeNames(){ return {"CONTINUOUS","DASHED","CENTER","DOTTED"}; }
static double textWidthF(const QString& s,double h){
    static QFont f("Arial"); static bool init=false;
    if(!init){ f.setPixelSize(100); init=true; }
    QFontMetricsF fm(f); return fm.horizontalAdvance(s)/100.0*h;
}
/* ------------------------------ entities --------------------------------- */
struct Layer { int color=7; QString ltype="CONTINUOUS"; bool on=true; };
struct View  { QString name; QPointF c{0,0}; double s=4.0; };
struct Grip  { QPointF p; };
struct Ent {
    enum Type { E_LINE,E_CIRCLE,E_ARC,E_PLINE,E_POINT,E_TEXT,E_DIM } type=E_LINE;
    quint64 id=0; QString layer="0"; int color=256; QString ltype; // ""=bylayer
    QPointF a,b,c;                 // line a-b | circle/arc center c | text pos a | dim p1=a p2=b pos=c
    double r=0,a0=0,a1=0;
    QVector<QPointF> p; bool closed=false;
    QString text; double h=2.5,rot=0; int dimStyle=0; // 0 H 1 V 2 aligned
    QVector<QPolygonF> polys() const;
    QRectF bbox() const;
    double nearest(const QPointF& pt,QPointF* cp=nullptr) const;
    QVector<Grip> grips() const;
    void applyGrip(int idx,QPointF np);
    Ent moved(QPointF d) const; Ent rotated(QPointF c,double ang) const;
    Ent scaled(QPointF c,double f) const; Ent mirrored(QPointF p,QPointF q) const;
    double length() const;
};
struct Doc {
    QVector<Ent> ents; QMap<QString,Layer> layers; QString curLayer="0";
    QMap<QString,QVector<quint64>> groups; QMap<QString,View> views;
    quint64 nextId=1; QString path; bool modified=false;
    Doc(){ layers["0"]=Layer(); }
    int idx(quint64 id) const { for(int i=0;i<ents.size();++i) if(ents[i].id==id) return i; return -1; }
    Ent* find(quint64 id){ int i=idx(id); return i<0?nullptr:&ents[i]; }
};
struct Snap { QVector<Ent> ents; QMap<QString,Layer> layers;
    QMap<QString,QVector<quint64>> groups; QString curLayer; quint64 nextId=1; };
struct DimGeom { QVector<QPair<QPointF,QPointF>> lines; QVector<QPolygonF> arrows;
    QPointF textPos; double textAng=0; QString text; QRectF textRect; };
static DimGeom dimGeom(const Ent& e){
    DimGeom g; double k=e.h; QPointF p1=e.a,p2=e.b,q=e.c; QPointF A,B,u;
    auto finish=[&](QPointF ext1s,QPointF ext1e,QPointF ext2s,QPointF ext2e,QPointF nrm){
        if(vlen(ext1e-ext1s)>1e-9) g.lines.append({ext1s,ext1e});
        if(vlen(ext2e-ext2s)>1e-9) g.lines.append({ext2s,ext2e});
        g.lines.append({A,B});
        double al=2.5*k*0.9, aw=0.85*k;
        QPolygonF t1; t1<<A<<A+u*al+vperp(u)*aw*0.5<<A+u*al-vperp(u)*aw*0.5;
        QPolygonF t2; t2<<B<<B-u*al+vperp(u)*aw*0.5<<B-u*al-vperp(u)*aw*0.5;
        g.arrows<<t1<<t2;
        g.textPos=(A+B)/2+nrm*(0.45*k);
        double ta=std::atan2(u.y(),u.x()); if(ta>PI/2+1e-9||ta<-PI/2-1e-9) ta+=PI;
        g.textAng=ta;
        double w=textWidthF(g.text,k);
        QPointF cx=g.textPos; QVector<QPointF> cs;
        QPointF dirc(std::cos(ta),std::sin(ta)), nrc=vperp(dirc);
        cs<<cx-dirc*w/2<<cx+dirc*w/2<<cx+dirc*w/2+nrc*k<<cx-dirc*w/2+nrc*k;
        QPolygonF tp(cs); g.textRect=tp.boundingRect();
    };
    if(e.dimStyle==0){
        double y=q.y(); A=QPointF(p1.x(),y); B=QPointF(p2.x(),y); u=QPointF(B.x()>A.x()?1:-1,0);
        g.text=fmt2(std::fabs(p2.x()-p1.x()));
        double s1=y>=p1.y()?1:-1,s2=y>=p2.y()?1:-1;
        finish(QPointF(p1.x(),p1.y()+0.5*k*s1),QPointF(p1.x(),y+1.0*k*s1),
               QPointF(p2.x(),p2.y()+0.5*k*s2),QPointF(p2.x(),y+1.0*k*s2),QPointF(0,1));
    } else if(e.dimStyle==1){
        double x=q.x(); A=QPointF(x,p1.y()); B=QPointF(x,p2.y()); u=QPointF(0,B.y()>A.y()?1:-1);
        g.text=fmt2(std::fabs(p2.y()-p1.y()));
        double s1=x>=p1.x()?1:-1,s2=x>=p2.x()?1:-1;
        finish(QPointF(p1.x()+0.5*k*s1,p1.y()),QPointF(x+1.0*k*s1,p1.y()),
               QPointF(p2.x()+0.5*k*s2,p2.y()),QPointF(x+1.0*k*s2,p2.y()),vperp(u));
    } else {
        u=vunit(p2-p1); if(vlen(u)<1e-9) u=QPointF(1,0);
        QPointF n=vperp(u); double off=vdot(q-p1,n);
        A=p1+n*off; B=p2+n*off; g.text=fmt2(vlen(p2-p1));
        double s=off>=0?1:-1;
        finish(p1+n*(0.5*k*s),p1+n*(off+1.0*k*s),p2+n*(0.5*k*s),p2+n*(off+1.0*k*s),n*s);
    }
    return g;
}
static QVector<QPointF> arcPts(QPointF c,double r,double a0,double a1,int n){
    double sw=sweepOf(a0,a1); QVector<QPointF> out; out.reserve(n+1);
    for(int i=0;i<=n;++i){ double t=a0+sw*i/n; out<<c+QPointF(std::cos(t),std::sin(t))*r; }
    return out;
}
// bounding box of points by min/max (QRectF::united() ignores zero-size rects, so it can't be used for this)
static QRectF ptsBounds(const QVector<QPointF>& ps){
    if(ps.isEmpty()) return QRectF();
    double x0=ps[0].x(),x1=x0,y0=ps[0].y(),y1=y0;
    for(auto& q:ps){ x0=std::min(x0,q.x()); x1=std::max(x1,q.x()); y0=std::min(y0,q.y()); y1=std::max(y1,q.y()); }
    return QRectF(QPointF(x0,y0),QPointF(x1,y1));
}
QVector<QPolygonF> Ent::polys() const {
    QVector<QPolygonF> out;
    switch(type){
    case E_LINE:{ QPolygonF p; p<<a<<b; out<<p; break; }
    case E_CIRCLE: out<<QPolygonF(arcPts(c,r,0,2*PI-1e-6,72)); break;
    case E_ARC: out<<QPolygonF(arcPts(c,r,a0,a1,64)); break;
    case E_PLINE:{ QPolygonF p; for(auto&v:this->p)p<<v; if(closed&&p.size()>2)p<<p.first(); out<<p; break; }
    case E_POINT:{ QPolygonF p; p<<a; out<<p; break; }
    case E_TEXT:{ double w=textWidthF(text,h); QPointF d(std::cos(rot),std::sin(rot)),n=vperp(d);
        QPolygonF p; p<<a<<a+d*w<<a+d*w+n*h<<a+n*h<<a; out<<p; break; }
    case E_DIM:{ DimGeom g=dimGeom(*this);
        for(auto&L:g.lines){ QPolygonF p; p<<L.first<<L.second; out<<p; }
        for(auto&ar:g.arrows) out<<ar;
        QPolygonF tr; tr<<g.textRect.topLeft()<<g.textRect.topRight()<<g.textRect.bottomRight()<<g.textRect.bottomLeft()<<g.textRect.topLeft();
        out<<tr; break; }
    }
    return out;
}
QRectF Ent::bbox() const {
    switch(type){
    case E_LINE: return QRectF(a,b).normalized();
    case E_CIRCLE: return QRectF(c.x()-r,c.y()-r,2*r,2*r);
    case E_ARC:{ QVector<QPointF> ps; ps<<c+QPointF(std::cos(a0),std::sin(a0))*r<<c+QPointF(std::cos(a1),std::sin(a1))*r;
        double sw=sweepOf(a0,a1);
        for(int q=0;q<4;++q){ double t=q*PI/2; if(normAng(t-a0)<=sw) ps<<c+QPointF(std::cos(t),std::sin(t))*r; }
        return ptsBounds(ps); }
    case E_PLINE: return ptsBounds(p);
    case E_POINT: return QRectF(a.x()-0.5,a.y()-0.5,1,1);
    case E_TEXT: case E_DIM:{ QRectF b; for(auto&pl:polys()) b=b.united(pl.boundingRect()); return b; }
    }
    return QRectF();
}
double Ent::nearest(const QPointF& pt,QPointF* cp) const {
    double best=1e300; QPointF bc=pt;
    auto trySeg=[&](QPointF x,QPointF y){ QPointF c; double d=distToSeg(pt,x,y,&c); if(d<best){best=d;bc=c;} };
    switch(type){
    case E_LINE: trySeg(a,b); break;
    case E_CIRCLE:{ QPointF u=vunit(pt-c); if(vlen(pt-c)<1e-12)u=QPointF(1,0);
        bc=c+u*r; best=std::fabs(vlen(pt-c)-r); break; }
    case E_ARC:{ double th=normAng(std::atan2(pt.y()-c.y(),pt.x()-c.x())); double sw=sweepOf(a0,a1);
        if(normAng(th-a0)<=sw){ bc=c+QPointF(std::cos(th),std::sin(th))*r; best=std::fabs(vlen(pt-c)-r); }
        else { QPointF e0=c+QPointF(std::cos(a0),std::sin(a0))*r, e1=c+QPointF(std::cos(a1),std::sin(a1))*r;
            double d0=vlen(pt-e0),d1=vlen(pt-e1); if(d0<d1){best=d0;bc=e0;}else{best=d1;bc=e1;} } break; }
    case E_PLINE:{ int n=p.size(); int m=closed?n:n-1;
        for(int i=0;i<m;++i) trySeg(p[i],p[(i+1)%n]); break; }
    case E_POINT: best=vlen(pt-a); bc=a; break;
    case E_TEXT: case E_DIM:
        for(auto&pl:polys()) for(int i=0;i+1<pl.size();++i) trySeg(pl[i],pl[i+1]);
        break;
    }
    if(cp)*cp=bc; return best;
}
QVector<Grip> Ent::grips() const {
    QVector<Grip> g;
    switch(type){
    case E_LINE: g<<Grip{a}<<Grip{(a+b)/2}<<Grip{b}; break;
    case E_CIRCLE: g<<Grip{c};
        for(int q=0;q<4;++q) g<<Grip{c+QPointF(std::cos(q*PI/2),std::sin(q*PI/2))*r}; break;
    case E_ARC:{ double sw=sweepOf(a0,a1),am=a0+sw/2;
        g<<Grip{c}<<Grip{c+QPointF(std::cos(a0),std::sin(a0))*r}
         <<Grip{c+QPointF(std::cos(am),std::sin(am))*r}<<Grip{c+QPointF(std::cos(a1),std::sin(a1))*r}; break; }
    case E_PLINE: for(auto&v:p) g<<Grip{v}; break;
    case E_POINT: case E_TEXT: g<<Grip{a}; break;
    case E_DIM: g<<Grip{a}<<Grip{b}<<Grip{c}; break;
    }
    return g;
}
void Ent::applyGrip(int idx,QPointF np){
    switch(type){
    case E_LINE: if(idx==1){ QPointF d=np-(a+b)/2; a+=d; b+=d; } else if(idx==0) a=np; else b=np; break;
    case E_CIRCLE: if(idx==0){ c=np; } else r=std::max(1e-6,vlen(np-c)); break;
    case E_ARC:{ if(idx==0){ c=np; break; }
        double sw=sweepOf(a0,a1);
        QPointF e0=c+QPointF(std::cos(a0),std::sin(a0))*r, e1=c+QPointF(std::cos(a1),std::sin(a1))*r;
        QPointF em=c+QPointF(std::cos(a0+sw/2),std::sin(a0+sw/2))*r;
        QPointF p1=e0,p2=em,p3=e1;
        if(idx==1)p1=np; else if(idx==2)p2=np; else p3=np;
        QPointF nc; double nr,n0,n1;
        if(arc3p(p1,p2,p3,nc,nr,n0,n1)){ c=nc;r=nr;a0=n0;a1=n1; }
        break; }
    case E_PLINE: if(idx>=0&&idx<p.size()) p[idx]=np; break;
    case E_POINT: case E_TEXT: a=np; break;
    case E_DIM: if(idx==0)a=np; else if(idx==1)b=np; else c=np; break;
    }
}
Ent Ent::moved(QPointF d) const { Ent e=*this;
    e.a+=d;e.b+=d;e.c+=d; for(auto&v:e.p)v+=d; return e; }
Ent Ent::rotated(QPointF o,double ang) const { Ent e=*this;
    auto rp=[&](QPointF p){ return o+vrot(p-o,ang); };
    e.a=rp(a);e.b=rp(b);e.c=rp(c); for(auto&v:e.p)v=rp(v);
    if(type==E_ARC){ e.a0=normAng(a0+ang); e.a1=normAng(a1+ang); }
    if(type==E_TEXT) e.rot=rot+ang;
    if(type==E_DIM&&e.dimStyle<2){ double q=std::fmod(std::fabs(ang),PI);
        if(std::fabs(q-PI/2)<1e-6) e.dimStyle=1-e.dimStyle;
        else if(q>1e-6&&std::fabs(q-PI)>1e-6) e.dimStyle=2; }
    return e; }
Ent Ent::scaled(QPointF o,double f) const { Ent e=*this;
    auto sp=[&](QPointF p){ return o+(p-o)*f; };
    e.a=sp(a);e.b=sp(b);e.c=sp(c); for(auto&v:e.p)v=sp(v);
    e.r=r*f; if(type==E_TEXT)e.h=h*f; if(type==E_DIM)e.h=h*f; return e; }
static QPointF mirrorPt(QPointF p,QPointF a,QPointF b){
    QPointF u=vunit(b-a); QPointF d=p-a; return a+u*(2*vdot(d,u))-d;
}
Ent Ent::mirrored(QPointF m1,QPointF m2) const { Ent e=*this;
    e.a=mirrorPt(a,m1,m2);e.b=mirrorPt(b,m1,m2);e.c=mirrorPt(c,m1,m2);
    for(auto&v:e.p)v=mirrorPt(v,m1,m2);
    double phi=std::atan2(m2.y()-m1.y(),m2.x()-m1.x());
    if(type==E_ARC){ double n0=normAng(2*phi-a1),n1=normAng(2*phi-a0); e.a0=n0;e.a1=n1; }
    if(type==E_TEXT) e.rot=2*phi-rot;
    if(type==E_DIM&&e.dimStyle<2){
        double ax=std::fabs(std::cos(phi)),ay=std::fabs(std::sin(phi));
        if(std::fabs(ax-ay)<1e-6) e.dimStyle=1-e.dimStyle;
        else if(ax>1e-6&&ay>1e-6) e.dimStyle=2; }
    return e; }
double Ent::length() const {
    switch(type){
    case E_LINE: return vlen(b-a);
    case E_CIRCLE: return 2*PI*r;
    case E_ARC: return sweepOf(a0,a1)*r;
    case E_PLINE:{ double L=0; int n=p.size(),m=closed?n:n-1;
        for(int i=0;i<m;++i)L+=vlen(p[(i+1)%n]-p[i]); return L; }
    default: return 0; }
}
/* ------------------------------ forward decls ---------------------------- */
class Editor; class MainWindow; class Canvas; class Console;
enum Kind { KIdle,KPoint,KSelect,KPickOne,KTrimPick,KNumber,KString,KAny,KPan };
enum OsMode { OS_END=0,OS_MID,OS_CEN,OS_QUA,OS_NOD,OS_INT,OS_NEA,OS_GRID,OS_COUNT };
struct SnapHit { int type=-1; QPointF p; QString label; bool valid=false; };
QIcon makeIcon(const QString& n);
void showLayerDialog(Editor* ed,MainWindow* mw);
void showDraftingDialog(Editor* ed,MainWindow* mw,int tab);
void showHelpDialog(MainWindow* mw);
void showHistoryDialog(MainWindow* mw);
/* ------------------------------ canvas ----------------------------------- */
class Canvas : public QWidget {
public:
    explicit Canvas(QWidget* parent=nullptr):QWidget(parent){
        setMouseTracking(true); setFocusPolicy(Qt::StrongFocus);
        setCursor(Qt::BlankCursor); setAttribute(Qt::WA_OpaquePaintEvent);
        setMinimumSize(320,240);
    }
    Editor* ed=nullptr;
    QPointF center{0,0}; double scale=4.0;
    QPixmap cache; bool cacheValid=false;
    bool inside=false; QPoint mousePos; QPointF cursorW,effW; SnapHit snap;
    bool dragSel=false,dragMoved=false; QPoint dragStart; quint64 pressPick=0; bool pressShift=false;
    bool panning=false; QPoint panStart; QPointF panCenter0;
    QElapsedTimer wheelClock,midClock;
    QVariantAnimation* anim=nullptr; QPointF anC0,anC1; double anS0=1,anS1=1;
    QVector<View> prevViews;
    QPointF w2s(QPointF p) const { return QPointF((p.x()-center.x())*scale+width()/2.0,
                                                height()/2.0-(p.y()-center.y())*scale); }
    QPointF s2w(QPointF p) const { return QPointF((p.x()-width()/2.0)/scale+center.x(),
                                                center.y()-(p.y()-height()/2.0)/scale); }
    QRectF viewRect() const { return QRectF(s2w(QPointF(0,0)),s2w(QPointF(width(),height()))).normalized(); }
    void invalidate(){ cacheValid=false; update(); }
    void setView(QPointF c,double s){ center=c; scale=qBound(1e-7,s,1e9); invalidate(); }
    void pushPrev(){ prevViews.append(View{"",center,scale}); if(prevViews.size()>20)prevViews.removeFirst(); }
    void zoomPrev(){ if(prevViews.isEmpty())return; View v=prevViews.takeLast(); animateTo(v.c,v.s); }
    void zoomAt(double f,QPointF sp){
        QPointF w=s2w(sp); double ns=qBound(1e-7,scale*f,1e9);
        center=w-QPointF((sp.x()-width()/2.0)/ns,-(sp.y()-height()/2.0)/ns);
        scale=ns; invalidate();
    }
    void stopAnim(){ if(anim){ anim->stop(); anim->deleteLater(); anim=nullptr; } }
    void animateTo(QPointF c,double s){
        stopAnim(); anC0=center;anS0=scale;anC1=c;anS1=qBound(1e-7,s,1e9);
        anim=new QVariantAnimation(this); anim->setDuration(220);
        anim->setStartValue(0.0); anim->setEndValue(1.0);
        anim->setEasingCurve(QEasingCurve::OutCubic);
        connect(anim,&QVariantAnimation::valueChanged,this,[this](const QVariant& v){
            double t=v.toDouble(); center=anC0+(anC1-anC0)*t;
            scale=std::exp(std::log(anS0)+(std::log(anS1)-std::log(anS0))*t); invalidate(); });
        connect(anim,&QVariantAnimation::finished,this,[this](){ if(anim){anim->deleteLater();anim=nullptr;} });
        anim->start();
    }
    void zoomExtents(bool animate=true,double margin=1.06);
    void zoomWindow(QPointF a,QPointF b);
    QSize sizeHint() const override { return QSize(900,620); }
protected:
    void paintEvent(QPaintEvent*) override;
    void mousePressEvent(QMouseEvent*) override;
    void mouseMoveEvent(QMouseEvent*) override;
    void mouseReleaseEvent(QMouseEvent*) override;
    void mouseDoubleClickEvent(QMouseEvent*) override;
    void wheelEvent(QWheelEvent*) override;
    void enterEvent(QEvent*) override;
    void leaveEvent(QEvent*) override;
    void keyPressEvent(QKeyEvent*) override;
    void resizeEvent(QResizeEvent*) override;
};
/* ------------------------------ editor ----------------------------------- */
struct QItem { QString s; bool script=false; };
struct TrimResult { bool ok=false; QString msg; QVector<Ent> parts;
    QVector<QPointF> removed,added; };
class Editor : public QObject {
public:
    Doc doc; Canvas* cv=nullptr; Console* con=nullptr; MainWindow* mw=nullptr;
    // settings
    bool gridOn=true; double gridSp=10; bool snapOn=false; double snapSp=10;
    bool orthoOn=false; bool osnapOn=true; bool osMode[OS_COUNT]={true,true,true,false,false,true,false,false};
    int pickstyle=1; int curColor=256; QString curLtype; double dimScale=1;
    double defTextH=2.5,chamD1=10,chamD2=10,filR=5,offsetD=10;
    // command state
    QString cmd,lastCmd; int step=0; QVector<QPointF> pts; QString s1,s2;
    quint64 pickId1=0; QPointF pickAt1; int dimOv=-1;
    int kind=KIdle; QStringList opts; QString def; bool allowPV=false; QString promptText;
    QSet<quint64> sel,lastSel; bool selRemove=false; QVector<quint64> selOrder;
    QVector<quint64> edgeIds; QVector<quint64> sessionIds;
    Snap sessionSnap; bool sessionSaved=false,undoPushed=false;
    QVector<Snap> undoStack,redoStack;
    // grips / hover
    int hotGrip=-1; quint64 hotEnt=0; QPointF hotOrig; Ent hotPreview; bool hotValid=false;
    quint64 hoverId=0;
    // queue / script
    QList<QItem> queue; bool pumping=false; bool scriptRunning=false;
    int scriptDone=0,scriptTotal=0;
    QString lastDir;
    void attach(Canvas* c,Console* k,MainWindow* m){ cv=c;con=k;mw=m;cv->ed=this; }
    // console helpers
    void echo(const QString& s,const QString& cls="");
    void echoCmd(const QString& s);
    void err(const QString& s);
    void ask(int k,const QString& text,const QStringList& o={},const QString& d="",bool pv=false);
    void askIdle(); void reask();
    // input flow
    void runCommand(const QString& name,const QString& args="");
    void startCmd(const QString& name,const QString& args="");
    void submit(const QString& line);
    void feedText(const QString& in);
    void feedPoint(QPointF p);
    void feedPick(quint64 id,QPointF at,bool shift);
    void feedEnter();
    void cancel(bool msg=true);
    void finish(bool clearSel=true);
    void handleOption(const QString& o);
    void applyValue(double v);
    void pointAsValue(QPointF p);
    void handleString(const QString& s);
    void selKeyword(const QString& s);
    void postSelection();
    void transparent(const QString& s);
    void repeatLast();
    void queueInputs(const QStringList& l,bool script=false);
    void maybePump(); void pump();
    void runScriptFile(const QString& path);
    // doc ops
    Snap snapDoc(); void restoreSnap(const Snap& s);
    void pushUndo(); void ensureUndo(); void undo(int n); void redo();
    quint64 addEnt(Ent e);
    int eraseIds(const QSet<quint64>& ids);
    void mutate();
    void pruneRefs();
    // selection
    quint64 hitTest(QPointF sp,double tolPx=6.0);
    quint64 hitTestWorld(QPointF w,double tol);
    void pickAtScreen(QPointF sp,bool shift);
    void pickAtWorld(QPointF w,bool shift);
    void windowSel(QPointF w1,QPointF w2,bool crossing,bool additive);
    void selectAll(); void reportSel(int found,int dup);
    void expandGroup(QSet<quint64>& ids,quint64 seed);
    // snap
    SnapHit computeSnap(QPointF sp);
    QPointF effective(QPointF sp);
    bool basePoint(QPointF& b);
    void updateHover(QPointF sp);
    // geometry ops
    TrimResult computeTrim(const Ent& target,const QVector<const Ent*>& edges,QPointF pick,bool extend);
    void applyTrim(quint64 id,QPointF at,bool extend);
    bool chamferLines(quint64 id1,QPointF pk1,quint64 id2,QPointF pk2);
    bool filletLines(quint64 id1,QPointF pk1,quint64 id2,QPointF pk2);
    void cornerPline(quint64 id,bool fillet);
    bool offsetEnt(const Ent& e,double d,QPointF side,Ent& out);
    void explodeSel();
    void listSel();
    // grips
    bool gripAt(QPointF sp); void commitGrip(QPointF p); void clearHot();
    // render
    QColor entColor(const Ent& e); QPen entPen(const Ent& e,int mode);
    void drawEnt(QPainter& p,const Ent& e,int mode);
    void drawScene(QPainter& p,QSize sz);
    void drawOverlay(QPainter& p);
    QRectF docBBox();
    // files
    QString writeEntitiesDxf(const QVector<Ent>& es);
    QString writeDxf();
    bool readDxf(const QString& content,Doc& out,QString& errstr,int& skipped);
    bool openFile(QString path); bool saveFile(QString path);
    void newDrawing(); bool maybeSave();
    void exportPng(QString path); void exportSvg(QString path);
    void copyClip(); void pasteClip(QPointF at);
    void syncUi();
    QString colorName(int c){ return c==256?"BYLAYER":aciName(c).toUpper(); }
    bool parseColor(const QString& s,int& c);
    bool parseLtype(const QString& s,QString& lt);
    void setLayerCurrent(const QString& n);
    void viewCmdList();
};
/* ------------------------------ console ---------------------------------- */
class LineIn;
class Console : public QWidget {
public:
    Editor* ed; QTextEdit* hist; QLabel* lbl; LineIn* in;
    bool atPrompt=false; QStringList history; int histIdx=-1; QString draft;
    explicit Console(Editor* e,QWidget* parent=nullptr);
    void echoHtml(const QString& html);
    void prompt(const QString& s);
    void answer(const QString& s);
    void setLabel(const QString& s);
    QFont mono;
};
class LineIn : public QLineEdit {
public:
    Console* con=nullptr;
    explicit LineIn(QWidget* p=nullptr):QLineEdit(p){}
protected:
    void keyPressEvent(QKeyEvent* e) override;
};
Console::Console(Editor* e,QWidget* parent):QWidget(parent),ed(e){
    mono=QFontDatabase::systemFont(QFontDatabase::FixedFont); mono.setPointSize(10);
    hist=new QTextEdit(this); hist->setReadOnly(true); hist->setLineWrapMode(QTextEdit::NoWrap);
    hist->setFont(mono);
    hist->setStyleSheet("QTextEdit{background:#101418;color:#d5dbe3;border:none;}"
        "QScrollBar:vertical{background:#101418;width:10px;margin:0;}"
        "QScrollBar::handle:vertical{background:#2f3a44;border-radius:5px;min-height:24px;}"
        "QScrollBar::handle:vertical:hover{background:#3d4a56;}"
        "QScrollBar::add-line:vertical,QScrollBar::sub-line:vertical{height:0;}"
        "QScrollBar:horizontal{background:#101418;height:10px;margin:0;}"
        "QScrollBar::handle:horizontal{background:#2f3a44;border-radius:5px;min-width:24px;}"
        "QScrollBar::handle:horizontal:hover{background:#3d4a56;}"
        "QScrollBar::add-line:horizontal,QScrollBar::sub-line:horizontal{width:0;}");
    lbl=new QLabel("Command:",this);
    lbl->setStyleSheet("color:#6fc3ff;font-weight:bold;padding:0 6px;"); lbl->setFont(mono);
    in=new LineIn(this); in->con=this; in->setFont(mono);
    in->setStyleSheet("QLineEdit{background:#171c22;color:#e6edf3;border:1px solid #2a323c;"
                      "padding:4px 6px;selection-background-color:#2f7bff;}");
    in->setPlaceholderText("type a command (HELP / F1)  ·  x,y  @dx,dy  @dist<ang  ·  Enter repeats · Esc cancels");
    QHBoxLayout* row=new QHBoxLayout; row->setContentsMargins(0,2,0,0); row->setSpacing(0);
    row->addWidget(lbl); row->addWidget(in,1);
    QVBoxLayout* v=new QVBoxLayout(this); v->setContentsMargins(0,0,0,0); v->setSpacing(0);
    v->addWidget(hist,1); v->addLayout(row);
    setMinimumHeight(120);
    connect(in,&QLineEdit::returnPressed,this,[this](){
        QString t=in->text(); in->clear();
        history.removeAll(t); history.prepend(t); if(history.size()>200)history.removeLast();
        histIdx=-1; draft.clear(); ed->submit(t);
    });
}
void Console::echoHtml(const QString& html){
    if(atPrompt){ QTextCursor c=hist->textCursor(); c.movePosition(QTextCursor::End);
        c.insertText("\n"); atPrompt=false; }
    QTextCursor c=hist->textCursor(); c.movePosition(QTextCursor::End);
    c.insertHtml(html+"<br>"); hist->setTextCursor(c); hist->ensureCursorVisible();
}
void Console::prompt(const QString& s){
    QTextCursor c=hist->textCursor(); c.movePosition(QTextCursor::End);
    if(atPrompt) c.insertText("\n");
    QTextCharFormat f; f.setForeground(QColor("#d5dbe3")); f.setFont(mono);
    c.insertText(s+" ",f); atPrompt=true;
    hist->setTextCursor(c); hist->ensureCursorVisible();
}
void Console::answer(const QString& s){
    QTextCursor c=hist->textCursor(); c.movePosition(QTextCursor::End);
    QTextCharFormat f; f.setForeground(QColor("#ffd479")); f.setFont(mono);
    c.insertText(s+"\n",f); atPrompt=false;
    hist->setTextCursor(c); hist->ensureCursorVisible();
}
void Console::setLabel(const QString& s){ lbl->setText(s); }
/* ------------------------------ main window ------------------------------ */
class MainWindow : public QMainWindow {
public:
    Editor* ed; Canvas* cv; Console* con;
    QComboBox* layerCombo; QComboBox* colorCombo; QComboBox* ltypeCombo; QComboBox* viewCombo;
    QLabel* coordsLbl; QLabel* countLbl; QLabel* scriptLbl;
    QToolButton* tSnap; QToolButton* tGrid; QToolButton* tOrtho; QToolButton* tOsnap;
    QAction* aUndo; QAction* aRedo;
    QDialog* layerDlg=nullptr; QDialog* draftDlg=nullptr; QDialog* helpDlg=nullptr; QDialog* histDlg=nullptr;
    int newCount=1;
    QString layerSig;
    explicit MainWindow(QWidget* parent=nullptr):QMainWindow(parent){
        ed=new Editor; cv=new Canvas(this); con=new Console(ed,this);
        ed->attach(cv,con,this);
        setWindowTitle("MiniCAD R14"); setWindowIcon(makeIcon("app"));
        setCentralWidget(cv);
        QDockWidget* dock=new QDockWidget("Command Line  (F2 = text window)",this);
        dock->setFeatures(QDockWidget::DockWidgetMovable|QDockWidget::DockWidgetFloatable);
        dock->setWidget(con); dock->setStyleSheet("QDockWidget::title{background:#e2e5ea;padding:3px 8px;font-size:11px;}");
        addDockWidget(Qt::BottomDockWidgetArea,dock);
        buildToolbars(); buildMenus(); buildStatus(); buildShortcuts();
        resize(1300,840); setMinimumSize(980,620);
        ed->askIdle();
        cv->setFocus();
    }
    void setCoords(const QString& s){ coordsLbl->setText(s); }
    void rebuildLayerCombo(){
        QString sig=ed->doc.curLayer+"|"+ed->doc.layers.keys().join(",");
        for(auto it=ed->doc.layers.begin();it!=ed->doc.layers.end();++it)
            sig+=QString("|%1:%2:%3").arg(it.key()).arg(it->color).arg(it->on);
        if(sig==layerSig) return; layerSig=sig;
        QSignalBlocker b(layerCombo); layerCombo->clear();
        for(auto it=ed->doc.layers.begin();it!=ed->doc.layers.end();++it){
            QPixmap pm(12,12); pm.fill(Qt::transparent); QPainter p(&pm);
            p.fillRect(1,1,10,10,aciColor(it->color)); p.setPen(QColor("#555")); p.drawRect(0,0,11,11); p.end();
            layerCombo->addItem(QIcon(pm),it.key()+(it->on?"":" (off)"));
        }
        int i=layerCombo->findText(ed->doc.curLayer); if(i>=0)layerCombo->setCurrentIndex(i);
    }
    void rebuildViewCombo(){
        QSignalBlocker b(viewCombo); viewCombo->clear(); viewCombo->addItem("(named views)");
        for(auto& n:ed->doc.views.keys()) viewCombo->addItem(n);
    }
    void buildToolbars();
    void buildMenus();
    void buildStatus();
    void buildShortcuts();
protected:
    void closeEvent(QCloseEvent* e) override {
        if(ed->maybeSave()) e->accept(); else e->ignore();
    }
};
/* ==========================================================================
   EDITOR — core flow
   ========================================================================== */
void Editor::echo(const QString& s,const QString& cls){
    QString col = cls=="err"?"#ff7b72":cls=="cmd"?"#6fc3ff":cls=="val"?"#ffd479":
                  cls=="dim"?"#8b949e":cls=="ok"?"#7ee787":"#d5dbe3";
    con->echoHtml(QString("<span style='color:%1'>%2</span>").arg(col,s.toHtmlEscaped()));
}
void Editor::echoCmd(const QString& s){ echo("Command: "+s,"cmd"); }
void Editor::err(const QString& s){
    echo(s,"err");
    if(scriptRunning){ scriptRunning=false; queue.clear(); echo("Script aborted.","err"); cancel(false); }
}
void Editor::ask(int k,const QString& text,const QStringList& o,const QString& d,bool pv){
    kind=k; opts=o; def=d; allowPV=pv;
    QString full=text;
    if(!o.isEmpty()) full+=" or ["+o.join("/")+"]";
    if(!d.isEmpty()) full+=" <"+d+">";
    full+=":";
    promptText=full;
    con->prompt(full);
    con->setLabel(cmd.isEmpty()?"Command:":cmd+":");
    cv->setCursor(k==KPan?Qt::OpenHandCursor:Qt::BlankCursor);
    hoverId=0; cv->update();
    maybePump();
}
void Editor::askIdle(){
    kind=KIdle; cmd.clear(); opts.clear(); def.clear();
    con->setLabel("Command:"); con->atPrompt=false;
    cv->setCursor(Qt::BlankCursor); cv->update();
    maybePump();
}
void Editor::reask(){ con->prompt(promptText); con->setLabel(cmd+":"); maybePump(); }
void Editor::runCommand(const QString& name,const QString& args){
    if(scriptRunning) return;
    echoCmd(name+(args.isEmpty()?"":" "+args));
    startCmd(name,args);
}
void Editor::repeatLast(){
    if(lastCmd.isEmpty()){ echo("No previous command.","dim"); askIdle(); return; }
    echoCmd(lastCmd); startCmd(lastCmd);
}
void Editor::submit(const QString& line){
    if(kind==KIdle) echoCmd(line.trimmed().isEmpty()?lastCmd:line.trimmed());
    else con->answer(line);
    if(kind==KIdle && line.trimmed().isEmpty()){ repeatLast(); return; }
    feedText(line);
}
static QString resolveCommand(QString n){
    n=n.toUpper();
    static QMap<QString,QString> al={
        {"L","LINE"},{"C","CIRCLE"},{"A","ARC"},{"PL","PLINE"},{"REC","RECT"},{"RECTANG","RECT"},
        {"PO","POINT"},{"T","TEXT"},{"DT","TEXT"},{"DLI","DIMLINEAR"},{"DAL","DIMALIGNED"},
        {"E","ERASE"},{"M","MOVE"},{"CO","COPY"},{"CP","COPY"},{"RO","ROTATE"},{"SC","SCALE"},
        {"MI","MIRROR"},{"O","OFFSET"},{"TR","TRIM"},{"EX","EXTEND"},{"CHA","CHAMFER"},{"F","FILLET"},
        {"X","EXPLODE"},{"DI","DIST"},{"DISTANCE","DIST"},{"AA","AREA"},{"LI","LIST"},{"LS","LIST"},
        {"LA","LAYER"},{"COL","COLOR"},{"COLOUR","COLOR"},{"LT","LINETYPE"},{"LTYPE","LINETYPE"},
        {"Z","ZOOM"},{"P","PAN"},{"V","VIEW"},{"SCR","SCRIPT"},{"U","UNDO"},{"G","GROUP"},{"UNG","UNGROUP"},
        {"OS","OSNAP"},{"DDOSNAP","OSNAP"},{"RE","REGEN"},{"RM","DSETTINGS"},{"DSETTINGS","OSNAP"},
        {"DDRMODES","OSNAP"},{"EXIT","QUIT"},{"?","HELP"},{"F1","HELP"},{"SE","DSETTINGS"},
        {"PROPS","CHPROP"},{"CH","CHPROP"},{"DDCHPROP","CHPROP"},{"PRINT","PNGOUT"},{"EXPLODE","EXPLODE"}
    };
    if(al.contains(n)) return al[n];
    static QSet<QString> cmds={"LINE","CIRCLE","ARC","PLINE","RECT","POINT","TEXT","DIMLINEAR","DIMALIGNED",
        "ERASE","MOVE","COPY","ROTATE","SCALE","MIRROR","OFFSET","TRIM","EXTEND","CHAMFER","FILLET","EXPLODE",
        "CHPROP","SELECT","DIST","AREA","LIST","ID","STATUS","GRID","SNAP","ORTHO","OSNAP","LAYER","COLOR",
        "LINETYPE","DIMSCALE","PICKSTYLE","ZOOM","PAN","VIEW","REGEN","SCRIPT","OPEN","SAVE","SAVEAS","QSAVE",
        "NEW","UNDO","REDO","GROUP","UNGROUP","COPYCLIP","PASTECLIP","PNGOUT","SVGOUT","DELAY","HELP","QUIT"};
    return cmds.contains(n)?n:QString();
}
void Editor::feedText(const QString& in){
    QString t=in.trimmed();
    if(kind==KString){ handleString(t); return; }
    if(t.startsWith('\'')){ transparent(t.mid(1)); return; }
    if(kind==KIdle){
        if(t.isEmpty()){ feedEnter(); return; }
        QStringList parts=tokenize(t);
        QString name=resolveCommand(parts.value(0));
        if(name.isEmpty()){ err("Unknown command '"+parts.value(0)+"'.  Type HELP or press F1."); askIdle(); return; }
        startCmd(name,parts.mid(1).join(" "));
        return;
    }
    if(t.isEmpty()){ feedEnter(); return; }
    // option match
    for(const QString& o:opts){
        QString abbr; for(QChar ch:o) if(ch.isUpper()||ch.isDigit()) abbr+=ch;
        if(t.compare(o,Qt::CaseInsensitive)==0 || (!abbr.isEmpty()&&t.compare(abbr,Qt::CaseInsensitive)==0)){
            handleOption(o); return;
        }
    }
    bool ok=false; double v=t.toDouble(&ok);
    if(kind==KSelect){ selKeyword(t); return; }
    if(kind==KPickOne||kind==KTrimPick){
        QPointF p; QPointF base; bool hb=basePoint(base);
        extern bool parseCoord(const QString&,QPointF,bool,QPointF&);
        if(parseCoord(t,base,hb,p)){ pickAtWorld(p,false); return; }
        err("Invalid input — pick an object, type an option, or enter coordinates."); reask(); return;
    }
    if(kind==KPoint){
        // scale factor nX
        if((t.endsWith('x',Qt::CaseInsensitive)) && cmd=="ZOOM"){
            QString n=t.left(t.size()-1); double f=n.toDouble(&ok);
            if(ok&&f>0){ cv->pushPrev(); cv->zoomAt(f,QPointF(cv->width()/2.0,cv->height()/2.0)); finish(); return; }
        }
        if(ok){
            QPointF base;
            if(basePoint(base)){
                QPointF dir=cv->cursorW-base;
                if(orthoOn){ if(std::fabs(dir.x())>=std::fabs(dir.y())) dir=QPointF(dir.x()>=0?1:-1,0);
                             else dir=QPointF(0,dir.y()>=0?1:-1); }
                dir=vunit(dir);
                if(vlen(dir)<1e-9){ err("Point the cursor in a direction first."); reask(); return; }
                feedPoint(base+dir*v); return;
            }
            if(cmd=="ZOOM"&&v>0){ cv->pushPrev(); cv->zoomAt(v,QPointF(cv->width()/2.0,cv->height()/2.0)); finish(); return; }
            err("Invalid point."); reask(); return;
        }
        QPointF base; bool hb=basePoint(base); QPointF p;
        extern bool parseCoord(const QString&,QPointF,bool,QPointF&);
        if(parseCoord(t,base,hb,p)){ feedPoint(p); return; }
        err("Invalid point. Use x,y  @dx,dy  @dist<angle."); reask(); return;
    }
    if(kind==KNumber){
        if(ok){ applyValue(v); return; }
        QPointF base; bool hb=basePoint(base); QPointF p;
        extern bool parseCoord(const QString&,QPointF,bool,QPointF&);
        if(allowPV&&parseCoord(t,base,hb,p)){ pointAsValue(p); return; }
        err("Invalid number."); reask(); return;
    }
    if(kind==KAny){
        if(ok){ applyValue(v); return; }
        err("Invalid option or number."); reask(); return;
    }
    if(kind==KPan){
        QPointF base; bool hb=basePoint(base); QPointF p;
        extern bool parseCoord(const QString&,QPointF,bool,QPointF&);
        if(parseCoord(t,base,hb,p)){ feedPoint(p); return; }
        err("Invalid point."); reask(); return;
    }
    err("Invalid input."); reask();
}
bool parseCoord(const QString& in,QPointF base,bool hasBase,QPointF& out){
    QString t=in; t.remove(' ');
    bool rel=t.startsWith('@'); if(rel)t=t.mid(1);
    if(rel&&!hasBase) return false;
    QPointF org=rel?base:QPointF(0,0);
    if(t.contains('<')){
        QStringList p=t.split('<',SkipEmpty); if(p.size()!=2)return false;
        bool o1,o2; double d=p[0].toDouble(&o1),a=p[1].toDouble(&o2);
        if(!o1||!o2)return false;
        out=org+QPointF(std::cos(rad(a)),std::sin(rad(a)))*d; return true;
    }
    if(t.contains(',')){
        QStringList p=t.split(','); if(p.size()<2||p.size()>3)return false;
        bool o1,o2; double x=p[0].toDouble(&o1),y=p[1].toDouble(&o2);
        if(!o1||!o2)return false;
        out=org+QPointF(x,y); return true;
    }
    return false;
}
void Editor::transparent(const QString& s){
    QStringList p=tokenize(s.toUpper());
    if(p.isEmpty()){ reask(); return; }
    if(p[0]=="REGEN"||p[0]=="RE"){ cv->invalidate(); echo("Regenerating model.","dim"); reask(); return; }
    if(p[0]!="ZOOM"&&p[0]!="Z"){ err("Only 'ZOOM and 'REGEN are transparent."); reask(); return; }
    QString a=p.value(1,"E");
    cv->pushPrev();
    if(a=="E") cv->zoomExtents();
    else if(a=="A") cv->zoomExtents(true,1.15);
    else if(a=="P") cv->zoomPrev();
    else if(a=="I") cv->zoomAt(2,QPointF(cv->width()/2.0,cv->height()/2.0));
    else if(a=="O") cv->zoomAt(0.5,QPointF(cv->width()/2.0,cv->height()/2.0));
    else { bool ok; double f=a.toDouble(&ok);
        if(a.endsWith('X')) f=a.left(a.size()-1).toDouble(&ok);
        if(ok&&f>0) cv->zoomAt(f,QPointF(cv->width()/2.0,cv->height()/2.0));
        else { err("Use 'ZOOM E / A / P / I / O / nX."); } }
    reask();
}
/* ------------------------- queue / script -------------------------------- */
void Editor::queueInputs(const QStringList& l,bool script){
    for(int i=l.size()-1;i>=0;--i) queue.prepend(QItem{l[i],script});
    maybePump();
}
void Editor::maybePump(){
    if(queue.isEmpty()||pumping) return;
    QTimer::singleShot(0,this,[this](){ pump(); });
}
void Editor::pump(){
    if(pumping||queue.isEmpty()) return;
    pumping=true;
    QItem it=queue.takeFirst();
    QString t=it.s.trimmed();
    if(it.script){
        if(t.startsWith(';')||t.startsWith("//")){ pumping=false; maybePump(); return; }
        scriptDone++;
        echo("scr> "+it.s,"dim");
        if(t.toUpper().startsWith("DELAY")){
            bool ok; int ms=t.mid(5).trimmed().toInt(&ok);
            pumping=false;
            QTimer::singleShot(ok?qBound(0,ms,60000):100,this,[this](){ pump(); });
            syncUi(); return;
        }
        if(kind==KIdle&&!t.isEmpty()) echoCmd(t);
        else if(kind!=KIdle) con->answer(it.s);
        feedText(it.s);
        if(scriptRunning&&scriptDone>=scriptTotal&&queue.isEmpty()){
            scriptRunning=false; echo("Script finished ("+QString::number(scriptTotal)+" lines).","ok");
        }
    } else {
        if(kind==KIdle&&!t.isEmpty()) echoCmd(t);
        else con->answer(it.s);
        feedText(it.s);
    }
    pumping=false;
    syncUi();
    maybePump();
}
void Editor::runScriptFile(const QString& path){
    if(scriptRunning){ err("A script is already running."); return; }
    QFile f(path);
    if(!f.open(QIODevice::ReadOnly|QIODevice::Text)){ err("Cannot open script: "+path); return; }
    QString content=QString::fromUtf8(f.readAll()); f.close();
    QStringList lines=content.split('\n');
    for(auto& l:lines) l.remove('\r');
    while(!lines.isEmpty()&&lines.last().trimmed().isEmpty()) lines.removeLast();
    if(lines.isEmpty()){ err("Script is empty."); return; }
    scriptRunning=true; scriptDone=0; scriptTotal=lines.size();
    echo("Running script: "+QFileInfo(path).fileName()+"  ("+QString::number(lines.size())+" lines, Esc stops)","cmd");
    queueInputs(lines,true);
    syncUi();
}
/* ------------------------- command start --------------------------------- */
static bool cmdNeedsSel(const QString& c){
    static QSet<QString> s={"ERASE","MOVE","COPY","ROTATE","SCALE","MIRROR","EXPLODE","LIST",
                            "CHPROP","TRIM","EXTEND","SELECT","COPYCLIP"};
    return s.contains(c);
}
void Editor::startCmd(const QString& name,const QString& args){
    if(!cmd.isEmpty()||kind!=KIdle){ echo("*Cancel*","err"); }
    cmd=name; step=0; pts.clear(); s1.clear(); s2.clear(); pickId1=0; dimOv=-1;
    sessionIds.clear(); sessionSaved=false; undoPushed=false;
    selRemove=false; selOrder.clear(); edgeIds.clear(); clearHot(); hoverId=0;
    if(cmdNeedsSel(name)&&!sel.isEmpty()&&name!="SELECT"&&name!="COPYCLIP"){
        echo(QString::number(sel.size())+" preselected object(s).","dim");
        postSelection();
    }
    else if(cmdNeedsSel(name)){
        sel.clear();
        ask(KSelect,name=="TRIM"?"Select cutting edges (Enter = all)":
                      name=="EXTEND"?"Select boundary edges (Enter = all)":"Select objects");
    }
    else if(name=="LINE"||name=="PLINE") ask(KPoint,"Specify first point");
    else if(name=="CIRCLE") ask(KPoint,"Specify center point",{"3P","2P"});
    else if(name=="ARC") ask(KPoint,"Specify start point",{"Center"});
    else if(name=="RECT") ask(KPoint,"Specify first corner");
    else if(name=="POINT") ask(KPoint,"Specify a point");
    else if(name=="TEXT") ask(KPoint,"Specify start point");
    else if(name=="DIMLINEAR") ask(KPoint,"Specify first extension line origin");
    else if(name=="DIMALIGNED") ask(KPoint,"Specify first extension line origin");
    else if(name=="OFFSET") ask(KNumber,"Specify offset distance",{},fmt(offsetD));
    else if(name=="CHAMFER") ask(KPickOne,"Select first line",{"Distance","Polyline"});
    else if(name=="FILLET") ask(KPickOne,"Select first line",{"Radius","Polyline"});
    else if(name=="DIST") ask(KPoint,"Specify first point");
    else if(name=="AREA") ask(KPoint,"Specify first point",{"Undo"});
    else if(name=="ID") ask(KPoint,"Specify point");
    else if(name=="GROUP") ask(KString,"Enter group name",{"?"});
    else if(name=="UNGROUP") ask(KString,"Enter group name to dissolve",{"?"});
    else if(name=="VIEW") ask(KAny,"Enter view option",{"Save","Restore","Delete","?"});
    else if(name=="ZOOM") ask(KPoint,"Specify window corner or scale factor",
                              {"All","Center","Extents","Previous","In","Out","Scale"});
    else if(name=="PAN"){ ask(KPan,"Drag to pan (Enter or Esc to exit)"); }
    else if(name=="GRID") ask(KAny,"Enter grid spacing or",{"ON","OFF"},gridOn?"ON":"OFF");
    else if(name=="SNAP") ask(KAny,"Enter snap spacing or",{"ON","OFF"},snapOn?"ON":"OFF");
    else if(name=="ORTHO") ask(KAny,"Enter mode",{"ON","OFF"},orthoOn?"ON":"OFF");
    else if(name=="OSNAP"){
        if(!args.isEmpty()){ handleString(args); finish(); }
        else { showDraftingDialog(this,mw,1); finish(); }
    }
    else if(name=="LAYER"){
        if(!args.isEmpty()){ handleString(args); finish(); }
        else { showLayerDialog(this,mw); finish(); }
    }
    else if(name=="COLOR") ask(KString,"New object color",{},colorName(curColor));
    else if(name=="LINETYPE") ask(KString,"New object linetype (or ?)",{},curLtype.isEmpty()?"BYLAYER":curLtype);
    else if(name=="DIMSCALE") ask(KNumber,"New dimension scale",{},fmt(dimScale));
    else if(name=="PICKSTYLE") ask(KNumber,"New PICKSTYLE (0=off 1=groups)",{},QString::number(pickstyle));
    else if(name=="UNDO") ask(KNumber,"Enter number of operations to undo",{},"1");
    else if(name=="REDO"){ redo(); finish(); }
    else if(name=="SCRIPT"){
        QString p=args;
        if(p.isEmpty()){
            if(scriptRunning){ err("A script is already running."); finish(); return; }
            p=QFileDialog::getOpenFileName(mw,"Run Script",lastDir,"Scripts (*.scr);;Text (*.txt);;All files (*)");
        }
        if(!p.isEmpty()){ lastDir=QFileInfo(p).absolutePath(); runScriptFile(p); }
        finish();
    }
    else if(name=="OPEN"){
        QString p=args;
        if(p.isEmpty()){
            if(scriptRunning){ err("OPEN needs a filename inside scripts."); finish(); return; }
            if(!maybeSave()){ finish(); return; }
            p=QFileDialog::getOpenFileName(mw,"Open Drawing",lastDir,"DXF drawings (*.dxf);;All files (*)");
        }
        if(!p.isEmpty()) openFile(p);
        finish();
    }
    else if(name=="SAVE"||name=="QSAVE"||name=="SAVEAS"){
        QString p=(name=="SAVEAS")?args:(args.isEmpty()?doc.path:args);
        if(p.isEmpty()){
            if(scriptRunning){ err("SAVEAS needs a filename inside scripts."); finish(); return; }
            QString sugg=doc.path.isEmpty()?QString("Drawing%1.dxf").arg(mw->newCount):doc.path;
            p=QFileDialog::getSaveFileName(mw,"Save Drawing As",lastDir.isEmpty()?sugg:lastDir+"/"+QFileInfo(sugg).fileName(),
                                           "DXF R12 (*.dxf)");
        }
        if(!p.isEmpty()){ if(!p.endsWith(".dxf",Qt::CaseInsensitive))p+=".dxf"; saveFile(p); }
        finish();
    }
    else if(name=="NEW"){ newDrawing(); finish(); }
    else if(name=="STATUS"){
        int nL=0,nC=0,nA=0,nP=0,nT=0,nD=0,nO=0;
        for(auto& e:doc.ents){ switch(e.type){ case Ent::E_LINE:nL++;break;case Ent::E_CIRCLE:nC++;break;
            case Ent::E_ARC:nA++;break;case Ent::E_PLINE:nP++;break;case Ent::E_TEXT:nT++;break;
            case Ent::E_DIM:nD++;break;default:nO++; } }
        QRectF b=docBBox();
        echo("---- STATUS ----","cmd");
        echo(QString("%1 objects: %2 lines, %3 circles, %4 arcs, %5 polylines, %6 texts, %7 dims, %8 points")
             .arg(doc.ents.size()).arg(nL).arg(nC).arg(nA).arg(nP).arg(nT).arg(nD).arg(nO));
        echo("Layers: "+QString::number(doc.layers.size())+"   Groups: "+QString::number(doc.groups.size())+
             "   Named views: "+QString::number(doc.views.size()));
        if(!b.isNull()) echo("Extents: "+fmtPt(b.bottomLeft())+" .. "+fmtPt(b.topRight()));
        echo("View center "+fmtPt(cv->center)+"   scale "+fmt(cv->scale)+" px/unit");
        echo(QString("GRID %1 (%2)  SNAP %3 (%4)  ORTHO %5  OSNAP %6  PICKSTYLE %7")
             .arg(gridOn?"ON":"OFF").arg(fmt(gridSp)).arg(snapOn?"ON":"OFF").arg(fmt(snapSp))
             .arg(orthoOn?"ON":"OFF").arg(osnapOn?"ON":"OFF").arg(pickstyle));
        echo("Undo depth: "+QString::number(undoStack.size())+"   Redo depth: "+QString::number(redoStack.size()));
        finish();
    }
    else if(name=="HELP"){ showHelpDialog(mw); finish(); }
    else if(name=="REGEN"){ cv->invalidate(); echo("Regenerating model.","dim"); finish(); }
    else if(name=="PNGOUT"||name=="SVGOUT"){
        QString p=args; bool svg=(name=="SVGOUT");
        if(p.isEmpty()){
            if(scriptRunning){ err(name+" needs a filename inside scripts."); finish(); return; }
            p=QFileDialog::getSaveFileName(mw,svg?"Export SVG":"Export PNG",lastDir,
                                           svg?"SVG (*.svg)":"PNG (*.png)");
        }
        if(!p.isEmpty()){
            QString ext=svg?".svg":".png";
            if(!p.endsWith(ext,Qt::CaseInsensitive))p+=ext;
            if(svg)exportSvg(p); else exportPng(p);
        }
        finish();
    }
    else if(name=="COPYCLIP"){
        if(sel.isEmpty()) ask(KSelect,"Select objects to copy");
        else { copyClip(); finish(); }
    }
    else if(name=="PASTECLIP"){
        QString cb=QApplication::clipboard()->text();
        if(!cb.startsWith("MINICAD14-CLIP")){ err("Clipboard has no MiniCAD objects."); finish(); }
        else ask(KPoint,"Specify insertion point");
    }
    else if(name=="DELAY") ask(KNumber,"Delay in milliseconds",{},"500");
    else if(name=="QUIT"){ if(maybeSave()) mw->close(); finish(); }
    else { err("Unknown command: "+name); finish(); }
    if(!args.isEmpty()&&name!="SCRIPT"&&name!="OPEN"&&name!="SAVE"&&name!="SAVEAS"&&name!="QSAVE"
       &&name!="OSNAP"&&name!="LAYER"&&name!="PNGOUT"&&name!="SVGOUT")
        queueInputs(tokenize(args));
    syncUi();
}
/* ------------------------- selection helpers ----------------------------- */
void Editor::expandGroup(QSet<quint64>& ids,quint64 seed){
    if(!pickstyle) { ids.insert(seed); return; }
    for(auto it=doc.groups.begin();it!=doc.groups.end();++it){
        if(it->contains(seed)){ for(auto id:*it) if(doc.idx(id)>=0) ids.insert(id);
            echo("Group "+it.key()+": "+QString::number(it->size())+" objects","dim"); return; }
    }
    ids.insert(seed);
}
void Editor::reportSel(int found,int dup){
    QString s=QString::number(found)+" found";
    if(dup>0) s+=" ("+QString::number(dup)+" duplicate)";
    if(sel.size()>found) s+=", "+QString::number(sel.size())+" total";
    echo(s,"dim");
}
quint64 Editor::hitTestWorld(QPointF w,double tol){
    for(int i=doc.ents.size()-1;i>=0;--i){
        const Ent& e=doc.ents[i];
        if(!doc.layers.value(e.layer).on) continue;
        if(e.nearest(w)<=tol) return e.id;
    }
    return 0;
}
quint64 Editor::hitTest(QPointF sp,double tolPx){ return hitTestWorld(cv->s2w(sp),tolPx/cv->scale); }
void Editor::pickAtWorld(QPointF w,bool shift){
    quint64 id=hitTestWorld(w,8.0/cv->scale);
    if(kind==KSelect){
        if(!id){ return; }
        QSet<quint64> ids; expandGroup(ids,id);
        int found=0,dup=0;
        if(selRemove){ for(auto x:ids){ if(sel.remove(x))found++; selOrder.removeAll(x);} }
        else for(auto x:ids){ if(sel.contains(x))dup++; else { sel.insert(x); selOrder.append(x); found++; } }
        reportSel(found,dup); cv->invalidate();
        return;
    }
    if(!id){ err("Nothing found at that point."); reask(); return; }
    feedPick(id,w,shift);
}
void Editor::pickAtScreen(QPointF sp,bool shift){
    if(kind!=KSelect) return;
    quint64 id=hitTest(sp);
    if(!id){ sel.clear(); selOrder.clear(); cv->invalidate(); return; }
    QSet<quint64> ids; expandGroup(ids,id);
    int found=0,dup=0;
    if(shift){ for(auto x:ids){ if(sel.remove(x))found++; selOrder.removeAll(x);} }
    else for(auto x:ids){ if(sel.contains(x))dup++; else { sel.insert(x); selOrder.append(x); found++; } }
    reportSel(found,dup); cv->invalidate();
}
static bool segHitsRect(QPointF a,QPointF b,const QRectF& r){
    if(r.contains(a)||r.contains(b)) return true;
    QPointF c[4]={r.topLeft(),r.topRight(),r.bottomRight(),r.bottomLeft()};
    for(int i=0;i<4;++i){ double t,u;
        if(lineLine(a,b,c[i],c[(i+1)%4],t,u)&&t>=-1e-9&&t<=1+1e-9&&u>=-1e-9&&u<=1+1e-9) return true; }
    return false;
}
void Editor::windowSel(QPointF w1,QPointF w2,bool crossing,bool additive){
    QRectF r=QRectF(w1,w2).normalized();
    QSet<quint64> ids;
    for(auto& e:doc.ents){
        if(!doc.layers.value(e.layer).on) continue;
        QRectF b=e.bbox();
        if(!crossing){ if(r.contains(b)) ids.insert(e.id); }
        else {
            bool hit=r.contains(b);
            if(!hit) for(auto& pl:e.polys()){
                for(int i=0;i+1<pl.size()&&!hit;++i) if(segHitsRect(pl[i],pl[i+1],r)) hit=true;
                if(hit)break;
            }
            if(hit) ids.insert(e.id);
        }
    }
    int found=0,dup=0;
    if(!additive){ sel.clear(); selOrder.clear(); }
    for(auto x:ids){ if(sel.contains(x))dup++; else { sel.insert(x); selOrder.append(x); found++; } }
    reportSel(found,dup); cv->invalidate();
}
void Editor::selectAll(){
    sel.clear(); selOrder.clear();
    for(auto& e:doc.ents) if(doc.layers.value(e.layer).on){ sel.insert(e.id); selOrder.append(e.id); }
    echo(QString::number(sel.size())+" found","dim"); cv->invalidate();
}
void Editor::selKeyword(const QString& s){
    QString t=s.toUpper();
    if(t=="ALL"){ selectAll(); reask(); return; }
    if(t=="P"){ int n=0; for(auto id:lastSel) if(doc.idx(id)>=0&&!sel.contains(id)){sel.insert(id);selOrder.append(id);n++;}
        reportSel(n,0); reask(); return; }
    if(t=="R"){ selRemove=true; ask(KSelect,"Remove objects"); return; }
    if(t=="A"){ selRemove=false; ask(KSelect,"Select objects"); return; }
    if(t=="U"){ if(!selOrder.isEmpty()){ quint64 id=selOrder.takeLast(); sel.remove(id); echo("1 removed","dim"); }
        cv->invalidate(); reask(); return; }
    QPointF base; bool hb=basePoint(base); QPointF p;
    if(parseCoord(t,base,hb,p)){ pickAtWorld(p,false); reask(); return; }
    err("Invalid selection keyword (ALL / P / R / A / U)."); reask();
}
void Editor::postSelection(){
    if(cmd=="TRIM"||cmd=="EXTEND"){
        edgeIds.clear();
        if(sel.isEmpty()){ for(auto& e:doc.ents) edgeIds.append(e.id); echo("All objects selected as edges.","dim"); }
        else for(auto id:sel) edgeIds.append(id);
        sel.clear(); selOrder.clear(); step=2;
        ask(KTrimPick,cmd=="TRIM"?"Select object to trim (Shift = extend)":"Select object to extend (Shift = trim)",{"Undo"});
        return;
    }
    if(sel.isEmpty()&&cmd!="SELECT"){ err("Nothing selected."); cancel(false); return; }
    if(cmd=="ERASE"){ ensureUndo(); int n=eraseIds(sel); echo(QString::number(n)+" erased","val"); finish(); return; }
    if(cmd=="SELECT"){ lastSel=sel; finish(false); return; }
    if(cmd=="COPYCLIP"){ copyClip(); finish(); return; }
    if(cmd=="EXPLODE"){ explodeSel(); finish(); return; }
    if(cmd=="LIST"){ listSel(); finish(); return; }
    if(cmd=="GROUP"){
        if(s1.isEmpty()){ err("Group name required."); cancel(false); return; }
        QString name=s1.toUpper();
        if(doc.groups.contains(name)){ err("Group "+name+" already exists."); cancel(false); return; }
        QVector<quint64> ids; for(auto id:sel) ids.append(id);
        doc.groups[name]=ids; mutate();
        echo("Group "+name+" created: "+QString::number(ids.size())+" objects.","ok");
        finish(); return;
    }
    if(cmd=="CHPROP"){ step=1; ask(KAny,"Change property",{"Color","Layer","LType"}); return; }
    step=1;
    if(cmd=="MOVE") ask(KPoint,"Specify base point");
    else if(cmd=="COPY") ask(KPoint,"Specify base point");
    else if(cmd=="ROTATE") ask(KPoint,"Specify base point");
    else if(cmd=="SCALE") ask(KPoint,"Specify base point");
    else if(cmd=="MIRROR") ask(KPoint,"Specify first point of mirror line");
}
/* ------------------------- finish / cancel ------------------------------- */
void Editor::finish(bool clearSel){
    if(!cmd.isEmpty()) lastCmd=cmd;
    if(!sel.isEmpty()) lastSel=sel;
    if(clearSel){ sel.clear(); selOrder.clear(); }
    cmd.clear(); step=0; pts.clear(); pickId1=0; edgeIds.clear(); sessionIds.clear();
    clearHot(); hoverId=0; cv->invalidate(); syncUi(); askIdle();
}
void Editor::cancel(bool msg){
    if(msg) echo("*Cancel*","err");
    if(scriptRunning){ scriptRunning=false; echo("Script stopped.","err"); }
    queue.clear();
    cmd.clear(); step=0; pts.clear(); pickId1=0; edgeIds.clear(); sessionIds.clear();
    sel.clear(); selOrder.clear(); clearHot(); hoverId=0;
    cv->invalidate(); syncUi(); askIdle();
}
/* ------------------------- doc / undo ------------------------------------ */
Snap Editor::snapDoc(){ Snap s; s.ents=doc.ents; s.layers=doc.layers; s.groups=doc.groups;
    s.curLayer=doc.curLayer; s.nextId=doc.nextId; return s; }
void Editor::restoreSnap(const Snap& s){
    doc.ents=s.ents; doc.layers=s.layers; doc.groups=s.groups; doc.curLayer=s.curLayer;
    doc.nextId=std::max(doc.nextId,s.nextId);
    pruneRefs(); mutate();
}
void Editor::pushUndo(){ undoStack.append(snapDoc()); if(undoStack.size()>100)undoStack.removeFirst();
    redoStack.clear(); }
void Editor::ensureUndo(){ if(!undoPushed){ pushUndo(); undoPushed=true; } }
void Editor::undo(int n){
    int done=0;
    for(int i=0;i<n;++i){
        if(undoStack.isEmpty()) break;
        redoStack.append(snapDoc()); restoreSnap(undoStack.takeLast()); done++;
    }
    if(done==0) echo("Nothing to undo.","dim");
    else echo(done==1?"UNDO complete.":QString("UNDO %1 operations.").arg(done),"ok");
}
void Editor::redo(){
    if(redoStack.isEmpty()){ echo("Nothing to redo.","dim"); return; }
    undoStack.append(snapDoc()); restoreSnap(redoStack.takeLast()); echo("REDO complete.","ok");
}
quint64 Editor::addEnt(Ent e){
    e.id=doc.nextId++;
    if(e.layer.isEmpty()) e.layer=doc.curLayer;
    if(!doc.layers.contains(e.layer)) doc.layers[e.layer]=Layer();
    doc.ents.append(e); return e.id;
}
void Editor::pruneRefs(){
    auto alive=[&](quint64 id){ return doc.idx(id)>=0; };
    for(auto it=sel.begin();it!=sel.end();) { if(!alive(*it)) it=sel.erase(it); else ++it; }
    for(auto it=lastSel.begin();it!=lastSel.end();) { if(!alive(*it)) it=lastSel.erase(it); else ++it; }
    selOrder.erase(std::remove_if(selOrder.begin(),selOrder.end(),[&](quint64 id){return !alive(id);}),selOrder.end());
    for(auto it=doc.groups.begin();it!=doc.groups.end();){
        it->erase(std::remove_if(it->begin(),it->end(),[&](quint64 id){return !alive(id);}),it->end());
        if(it->isEmpty()) it=doc.groups.erase(it); else ++it;
    }
    if(hoverId&&!alive(hoverId)) hoverId=0;
    if(hotEnt&&!alive(hotEnt)) clearHot();
}
int Editor::eraseIds(const QSet<quint64>& ids){
    int before=doc.ents.size();
    QVector<Ent> keep; for(auto& e:doc.ents) if(!ids.contains(e.id)) keep.append(e);
    doc.ents=keep; pruneRefs(); mutate();
    return before-doc.ents.size();
}
void Editor::mutate(){ doc.modified=true; cv->invalidate(); syncUi(); }
/* ------------------------- osnap ----------------------------------------- */
static const char* osNames[OS_COUNT]={"Endpoint","Midpoint","Center","Quadrant","Node","Intersection","Nearest","Grid"};
SnapHit Editor::computeSnap(QPointF sp){
    SnapHit best; double bestD=10.0; // px aperture
    double tolW=10.0/cv->scale;
    QPointF w=cv->s2w(sp);
    QVector<const Ent*> near;
    QRectF probe(w.x()-tolW*3,w.y()-tolW*3,tolW*6,tolW*6);
    for(auto& e:doc.ents){
        if(!doc.layers.value(e.layer).on) continue;
        if(e.bbox().adjusted(-tolW,-tolW,tolW,tolW).intersects(probe)) near.append(&e);
        if(near.size()>=24) break;
    }
    auto consider=[&](int type,QPointF p){
        double d=vlen(cv->w2s(p)-sp);
        double bias=type*0.01;
        if(d<=10.0 && d-bias<bestD){ bestD=d-bias; best=SnapHit{type,p,osNames[type],true}; }
    };
    for(const Ent* e:near){
        if(osMode[OS_END]){
            switch(e->type){
            case Ent::E_LINE: consider(OS_END,e->a); consider(OS_END,e->b); break;
            case Ent::E_ARC: consider(OS_END,e->c+QPointF(std::cos(e->a0),std::sin(e->a0))*e->r);
                             consider(OS_END,e->c+QPointF(std::cos(e->a1),std::sin(e->a1))*e->r); break;
            case Ent::E_PLINE: for(auto&v:e->p) consider(OS_END,v); break;
            case Ent::E_POINT: case Ent::E_TEXT: consider(OS_END,e->a); break;
            case Ent::E_DIM: consider(OS_END,e->a); consider(OS_END,e->b); break;
            default: break; }
        }
        if(osMode[OS_MID]){
            switch(e->type){
            case Ent::E_LINE: consider(OS_MID,(e->a+e->b)/2); break;
            case Ent::E_ARC:{ double am=e->a0+sweepOf(e->a0,e->a1)/2;
                consider(OS_MID,e->c+QPointF(std::cos(am),std::sin(am))*e->r); break; }
            case Ent::E_PLINE:{ int n=e->p.size(),m=e->closed?n:n-1;
                for(int i=0;i<m;++i) consider(OS_MID,(e->p[i]+e->p[(i+1)%n])/2); break; }
            default: break; }
        }
        if(osMode[OS_CEN]&&(e->type==Ent::E_CIRCLE||e->type==Ent::E_ARC)) consider(OS_CEN,e->c);
        if(osMode[OS_QUA]&&(e->type==Ent::E_CIRCLE||e->type==Ent::E_ARC)){
            for(int q=0;q<4;++q){ double t=q*PI/2;
                if(e->type==Ent::E_CIRCLE||normAng(t-e->a0)<=sweepOf(e->a0,e->a1))
                    consider(OS_QUA,e->c+QPointF(std::cos(t),std::sin(t))*e->r); }
        }
        if(osMode[OS_NOD]&&e->type==Ent::E_POINT) consider(OS_NOD,e->a);
        if(osMode[OS_NEA]){ QPointF cp; e->nearest(w,&cp); consider(OS_NEA,cp); }
    }
    if(osMode[OS_INT]&&near.size()>=2){
        struct P{ int k; QPointF a,b,c; double r,a0,a1; };
        QVector<P> prims;
        for(const Ent* e:near){
            if(prims.size()>=60) break;
            switch(e->type){
            case Ent::E_LINE: prims.append(P{0,e->a,e->b,QPointF(),0,0,0}); break;
            case Ent::E_CIRCLE: prims.append(P{1,QPointF(),QPointF(),e->c,e->r,0,0}); break;
            case Ent::E_ARC: prims.append(P{2,QPointF(),QPointF(),e->c,e->r,e->a0,e->a1}); break;
            case Ent::E_PLINE:{ int n=e->p.size(),m=e->closed?n:n-1;
                for(int i=0;i<m&&prims.size()<60;++i) prims.append(P{0,e->p[i],e->p[(i+1)%n],QPointF(),0,0,0}); break; }
            case Ent::E_DIM:{ DimGeom g=dimGeom(*e);
                for(auto&L:g.lines){ if(prims.size()>=60)break; prims.append(P{0,L.first,L.second,QPointF(),0,0,0}); } break; }
            default: break; }
        }
        auto onPrim=[](const P& pr,QPointF pt)->bool{
            double eps=1e-6;
            if(pr.k==0){ double t; return distToSeg(pt,pr.a,pr.b,nullptr,&t)<=eps; }
            if(std::fabs(vlen(pt-pr.c)-pr.r)>eps) return false;
            if(pr.k==1) return true;
            double th=normAng(std::atan2(pt.y()-pr.c.y(),pt.x()-pr.c.x()));
            return normAng(th-pr.a0)<=sweepOf(pr.a0,pr.a1)+1e-9;
        };
        for(int i=0;i<prims.size();++i) for(int j=i+1;j<prims.size();++j){
            const P&x=prims[i]; const P&y=prims[j]; QVector<QPointF> ips;
            if(x.k==0&&y.k==0){ double t,u; if(lineLine(x.a,x.b,y.a,y.b,t,u)) ips<<x.a+(x.b-x.a)*t; }
            else if(x.k==0||y.k==0){
                const P&L=x.k==0?x:y; const P&C=x.k==0?y:x;
                double t1,t2; int n=lineCircle(L.a,L.b,C.c,C.r,t1,t2);
                if(n>0)ips<<L.a+(L.b-L.a)*t1; if(n>1)ips<<L.a+(L.b-L.a)*t2;
            } else { QPointF p1,p2; int n=circleCircle(x.c,x.r,y.c,y.r,p1,p2);
                if(n>0)ips<<p1; if(n>1)ips<<p2; }
            for(auto& p:ips) if(onPrim(x,p)&&onPrim(y,p)) consider(OS_INT,p);
        }
    }
    if(osMode[OS_GRID]){
        QPointF g(std::round(w.x()/gridSp)*gridSp,std::round(w.y()/gridSp)*gridSp);
        consider(OS_GRID,g);
    }
    return best;
}
bool Editor::basePoint(QPointF& b){
    if(hotValid){ b=hotOrig; return true; }
    if(pts.isEmpty()) return false;
    if(cmd=="MOVE"||cmd=="COPY"||cmd=="ROTATE"||cmd=="SCALE"||cmd=="MIRROR"||cmd=="RECT"
       ||cmd=="ZOOM"||cmd=="PAN"||cmd=="TEXT"){ b=pts.first(); return true; }
    b=pts.last(); return true;
}
QPointF Editor::effective(QPointF sp){
    QPointF raw=cv->s2w(sp);
    cv->cursorW=raw;
    bool usePoint=(kind==KPoint||(kind==KNumber&&allowPV)||kind==KPan||hotValid);
    cv->snap=SnapHit();
    if(usePoint&&osnapOn){ cv->snap=computeSnap(sp); }
    QPointF p=raw;
    if(cv->snap.valid) p=cv->snap.p;
    else {
        QPointF base;
        if(orthoOn&&usePoint&&basePoint(base)){
            QPointF d=p-base;
            if(std::fabs(d.x())>=std::fabs(d.y())) p=QPointF(p.x(),base.y());
            else p=QPointF(base.x(),p.y());
        }
        if(snapOn&&usePoint) p=QPointF(std::round(p.x()/snapSp)*snapSp,std::round(p.y()/snapSp)*snapSp);
    }
    cv->effW=p;
    return p;
}
void Editor::updateHover(QPointF sp){
    if(kind==KIdle||kind==KSelect||kind==KPickOne||kind==KTrimPick){
        quint64 id=hitTest(sp);
        if(id!=hoverId){ hoverId=id; cv->invalidate(); }
    } else if(hoverId){ hoverId=0; cv->invalidate(); }
}
/* ------------------------- point dispatch -------------------------------- */
void Editor::feedPoint(QPointF p){
    if(kind==KNumber&&allowPV){ pointAsValue(p); return; }
    if(kind==KPan){
        if(step==0){ pts.clear(); pts<<p; step=1; ask(KPan,"Specify second point (or drag; Enter exits)"); }
        else { cv->pushPrev(); cv->setView(cv->center-(p-pts[0]),cv->scale); finish(); }
        return;
    }
    if(kind!=KPoint){ return; }
    // ---- per command ----
    if(cmd=="LINE"){
        if(step==0){ pts<<p; step=1; ask(KPoint,"Specify next point",{"Undo"}); return; }
        ensureUndo();
        Ent e; e.type=Ent::E_LINE; e.layer=doc.curLayer; e.color=curColor; e.ltype=curLtype;
        e.a=pts.last(); e.b=p;
        if(vlen(e.b-e.a)<1e-9){ err("Zero length line."); reask(); return; }
        sessionIds.append(addEnt(e)); pts<<p; mutate();
        QStringList o{"Undo"}; if(pts.size()>=3)o<<"Close";
        ask(KPoint,"Specify next point",o); return;
    }
    if(cmd=="PLINE"){
        if(step==0){ pts<<p; step=1; ask(KPoint,"Specify next point",{"Undo"}); return; }
        pts<<p;
        QStringList o{"Undo"}; if(pts.size()>=3)o<<"Close";
        ask(KPoint,"Specify next point",o); return;
    }
    if(cmd=="CIRCLE"){
        if(step==0){ pts<<p; step=1; ask(KNumber,"Specify radius of circle",{"Diameter"},"",true); return; }
        if(step==10){ pts<<p; step=11; ask(KPoint,"Specify second point"); return; }
        if(step==11){ pts<<p; step=12; ask(KPoint,"Specify third point"); return; }
        if(step==12){
            pts<<p; QPointF c; double r,a0,a1;
            if(!arc3p(pts[0],pts[1],pts[2],c,r,a0,a1)){ err("Points are collinear."); cancel(false); return; }
            ensureUndo(); Ent e; e.type=Ent::E_CIRCLE; e.layer=doc.curLayer; e.color=curColor; e.ltype=curLtype;
            e.c=c; e.r=r; addEnt(e); mutate(); finish(); return;
        }
        if(step==20){ pts<<p; step=21; ask(KPoint,"Specify second end of diameter"); return; }
        if(step==21){
            pts<<p; double r=vlen(pts[1]-pts[0])/2;
            if(r<1e-9){ err("Zero radius."); cancel(false); return; }
            ensureUndo(); Ent e; e.type=Ent::E_CIRCLE; e.layer=doc.curLayer; e.color=curColor; e.ltype=curLtype;
            e.c=(pts[0]+pts[1])/2; e.r=r; addEnt(e); mutate(); finish(); return;
        }
        return;
    }
    if(cmd=="ARC"){
        if(step==0){ pts<<p; step=1; ask(KPoint,"Specify second point"); return; }
        if(step==1){ pts<<p; step=2; ask(KPoint,"Specify end point"); return; }
        if(step==2){
            pts<<p; QPointF c; double r,a0,a1;
            if(!arc3p(pts[0],pts[1],pts[2],c,r,a0,a1)){ err("Points are collinear."); cancel(false); return; }
            ensureUndo(); Ent e; e.type=Ent::E_ARC; e.layer=doc.curLayer; e.color=curColor; e.ltype=curLtype;
            e.c=c;e.r=r;e.a0=a0;e.a1=a1; addEnt(e); mutate(); finish(); return;
        }
        if(step==30){ pts<<p; step=31; ask(KPoint,"Specify start point"); return; }
        if(step==31){ pts<<p; step=32; ask(KPoint,"Specify end point",{"Angle"},"",true); return; }
        if(step==32){
            QPointF c=pts[0],st=pts[1]; double r=vlen(st-c);
            if(r<1e-9){ err("Zero radius."); cancel(false); return; }
            double a0=normAng(std::atan2(st.y()-c.y(),st.x()-c.x()));
            double a1=normAng(std::atan2(p.y()-c.y(),p.x()-c.x()));
            if(std::fabs(normAng(a1-a0))<1e-9){ err("Zero sweep."); reask(); return; }
            ensureUndo(); Ent e; e.type=Ent::E_ARC; e.layer=doc.curLayer; e.color=curColor; e.ltype=curLtype;
            e.c=c;e.r=r;e.a0=a0;e.a1=a1; addEnt(e); mutate(); finish(); return;
        }
        return;
    }
    if(cmd=="RECT"){
        if(step==0){ pts<<p; step=1; ask(KPoint,"Specify other corner"); return; }
        if(std::fabs(p.x()-pts[0].x())<1e-9||std::fabs(p.y()-pts[0].y())<1e-9){ err("Zero area rectangle."); reask(); return; }
        ensureUndo(); Ent e; e.type=Ent::E_PLINE; e.layer=doc.curLayer; e.color=curColor; e.ltype=curLtype;
        e.closed=true; e.p<<pts[0]<<QPointF(p.x(),pts[0].y())<<p<<QPointF(pts[0].x(),p.y());
        addEnt(e); mutate(); finish(); return;
    }
    if(cmd=="POINT"){
        ensureUndo(); Ent e; e.type=Ent::E_POINT; e.layer=doc.curLayer; e.color=curColor; e.ltype=curLtype;
        e.a=p; addEnt(e); mutate(); finish(); return;
    }
    if(cmd=="TEXT"){
        pts<<p; step=1; ask(KNumber,"Specify height",{},fmt(defTextH),true); return;
    }
    if(cmd=="DIMLINEAR"||cmd=="DIMALIGNED"){
        if(step==0){ pts<<p; step=1; ask(KPoint,"Specify second extension line origin"); return; }
        if(step==1){ pts<<p; step=2;
            QStringList o; if(cmd=="DIMLINEAR") o=QStringList{"Horizontal","Vertical","Aligned"};
            ask(KPoint,"Specify dimension line location",o); return; }
        if(vlen(pts[1]-pts[0])<1e-9){ err("Extension line origins coincide."); cancel(false); return; }
        ensureUndo(); Ent e; e.type=Ent::E_DIM; e.layer=doc.curLayer; e.color=curColor; e.ltype=curLtype;
        e.a=pts[0]; e.b=pts[1]; e.c=p; e.h=2.5*dimScale;
        if(cmd=="DIMALIGNED") e.dimStyle=2;
        else if(dimOv>=0) e.dimStyle=dimOv;
        else { QPointF mid=(pts[0]+pts[1])/2;
            e.dimStyle=std::fabs(p.y()-mid.y())>=std::fabs(p.x()-mid.x())?0:1; }
        addEnt(e); mutate();
        echo("Dimension = "+dimGeom(e).text,"val");
        finish(); return;
    }
    if(cmd=="MOVE"){
        if(step==1){ pts<<p; step=2; ask(KPoint,"Specify second point (destination)"); return; }
        QPointF d=p-pts[0]; ensureUndo();
        for(auto id:sel){ int i=doc.idx(id); if(i>=0) doc.ents[i]=doc.ents[i].moved(d); }
        mutate(); echo((QString::number(sel.size())+" moved  (delta %1)").arg(fmtPt(d)),"val"); finish(); return;
    }
    if(cmd=="COPY"){
        if(step==1){ pts<<p; step=2; ask(KPoint,"Specify second point (Enter to exit)"); return; }
        QPointF d=p-pts[0]; ensureUndo();
        int n=0; for(auto id:sel){ int i=doc.idx(id); if(i>=0){ Ent cp=doc.ents[i]; cp.id=0; addEnt(cp.moved(d)); n++; } }
        mutate(); echo(QString::number(n)+" copied","val");
        ask(KPoint,"Specify second point (Enter to exit)"); return;
    }
    if(cmd=="ROTATE"){
        if(step==1){ pts<<p; step=2; ask(KNumber,"Specify rotation angle (degrees)",{},"",true); return; }
        return;
    }
    if(cmd=="SCALE"){
        if(step==1){ pts<<p; step=2; ask(KNumber,"Specify scale factor",{},"1",true); return; }
        return;
    }
    if(cmd=="MIRROR"){
        if(step==1){ pts<<p; step=2; ask(KPoint,"Specify second point of mirror line"); return; }
        if(vlen(p-pts[0])<1e-9){ err("Mirror line has zero length."); reask(); return; }
        pts<<p; step=3; ask(KAny,"Delete source objects?",{"Yes","No"},"No"); return;
    }
    if(cmd=="OFFSET"){
        if(step==2){
            int i=doc.idx(pickId1);
            if(i<0){ err("Object no longer exists."); step=1; ask(KPickOne,"Select object to offset"); return; }
            Ent out;
            if(!offsetEnt(doc.ents[i],offsetD,p,out)){ err("Cannot offset to that side."); reask(); return; }
            ensureUndo(); out.id=0; addEnt(out); mutate();
            step=1; ask(KPickOne,"Select object to offset (Enter to exit)"); return;
        }
        return;
    }
    if(cmd=="DIST"){
        if(step==0){ pts<<p; step=1; ask(KPoint,"Specify second point"); return; }
        QPointF d=p-pts[0]; double L=vlen(d);
        echo("Distance = "+fmt(L)+"   Angle = "+fmt2(deg(normAng(std::atan2(d.y(),d.x()))))+
             "   Delta X = "+fmt(d.x())+"   Delta Y = "+fmt(d.y()),"val");
        finish(); return;
    }
    if(cmd=="AREA"){
        pts<<p; ask(KPoint,"Specify next point (Enter = total)",{"Undo"}); return;
    }
    if(cmd=="ID"){ echo("X = "+fmt(p.x())+"   Y = "+fmt(p.y()),"val"); finish(); return; }
    if(cmd=="ZOOM"){
        if(step==0){ pts<<p; step=1; ask(KPoint,"Specify opposite corner"); return; }
        if(step==1){ cv->pushPrev(); cv->zoomWindow(pts[0],p); finish(); return; }
        if(step==10){ pts<<p; step=11;
            ask(KNumber,"Enter view height",{},fmt(cv->height()/cv->scale)); return; }
        return;
    }
    if(cmd=="PASTECLIP"){ pasteClip(p); finish(); return; }
    reask();
}
void Editor::pointAsValue(QPointF p){
    double v=0;
    if(cmd=="CIRCLE"&&(step==1||step==2)) v=vlen(p-pts[0]);
    else if(cmd=="ARC"&&step==32){ QPointF c=pts[0];
        v=deg(normAng(std::atan2(p.y()-c.y(),p.x()-c.x())-std::atan2(pts[1].y()-c.y(),pts[1].x()-c.x()))); }
    else if(cmd=="TEXT"&&step==1) v=vlen(p-pts[0]);
    else if(cmd=="TEXT"&&step==2) v=deg(normAng(std::atan2(p.y()-pts[0].y(),p.x()-pts[0].x())));
    else if(cmd=="ROTATE"&&step==2) v=deg(normAng(std::atan2(p.y()-pts[0].y(),p.x()-pts[0].x())));
    else if(cmd=="SCALE"&&step==2) v=vlen(p-pts[0]);
    else { reask(); return; }
    applyValue(v);
}
void Editor::applyValue(double v){
    if(cmd=="CIRCLE"&&step==1){
        if(v<=0){ err("Radius must be positive."); reask(); return; }
        ensureUndo(); Ent e; e.type=Ent::E_CIRCLE; e.layer=doc.curLayer; e.color=curColor; e.ltype=curLtype;
        e.c=pts[0]; e.r=v; addEnt(e); mutate(); finish(); return;
    }
    if(cmd=="CIRCLE"&&step==2){
        if(v<=0){ err("Diameter must be positive."); reask(); return; }
        ensureUndo(); Ent e; e.type=Ent::E_CIRCLE; e.layer=doc.curLayer; e.color=curColor; e.ltype=curLtype;
        e.c=pts[0]; e.r=v/2; addEnt(e); mutate(); finish(); return;
    }
    if(cmd=="ARC"&&step==33){
        if(std::fabs(v)<1e-9||std::fabs(v)>=360){ err("Invalid included angle."); reask(); return; }
        QPointF c=pts[0],st=pts[1]; double r=vlen(st-c);
        double a0=normAng(std::atan2(st.y()-c.y(),st.x()-c.x())),a1;
        if(v>0) a1=a0+rad(v); else { a1=a0; a0=a0+rad(v); }
        ensureUndo(); Ent e; e.type=Ent::E_ARC; e.layer=doc.curLayer; e.color=curColor; e.ltype=curLtype;
        e.c=c;e.r=r;e.a0=normAng(a0);e.a1=normAng(a1); addEnt(e); mutate(); finish(); return;
    }
    if(cmd=="TEXT"&&step==1){
        if(v<=0){ err("Height must be positive."); reask(); return; }
        defTextH=v; step=2; ask(KNumber,"Specify rotation angle of text",{},"0",true); return;
    }
    if(cmd=="TEXT"&&step==2){
        s1=QString::number(v); step=3; ask(KString,"Enter text"); return;
    }
    if(cmd=="ROTATE"&&step==2){
        ensureUndo(); double a=rad(v);
        for(auto id:sel){ int i=doc.idx(id); if(i>=0) doc.ents[i]=doc.ents[i].rotated(pts[0],a); }
        mutate(); echo((QString::number(sel.size())+" rotated %1°").arg(fmt(v)),"val"); finish(); return;
    }
    if(cmd=="SCALE"&&step==2){
        if(v<=0){ err("Scale factor must be positive."); reask(); return; }
        ensureUndo();
        for(auto id:sel){ int i=doc.idx(id); if(i>=0) doc.ents[i]=doc.ents[i].scaled(pts[0],v); }
        mutate(); echo((QString::number(sel.size())+" scaled ×%1").arg(fmt(v)),"val"); finish(); return;
    }
    if(cmd=="OFFSET"&&step==0){
        if(v<=0){ err("Distance must be positive."); reask(); return; }
        offsetD=v; step=1; ask(KPickOne,"Select object to offset (Enter to exit)"); return;
    }
    if(cmd=="CHAMFER"&&step==10){
        if(v<0){ err("Distance must be ≥ 0."); reask(); return; }
        chamD1=v; step=11; ask(KNumber,"Specify second chamfer distance",{},fmt(chamD1)); return;
    }
    if(cmd=="CHAMFER"&&step==11){
        if(v<0){ err("Distance must be ≥ 0."); reask(); return; }
        chamD2=v; echo("Chamfer distances: "+fmt(chamD1)+", "+fmt(chamD2),"val");
        step=0; ask(KPickOne,"Select first line",{"Distance","Polyline"}); return;
    }
    if(cmd=="FILLET"&&step==10){
        if(v<0){ err("Radius must be ≥ 0."); reask(); return; }
        filR=v; echo("Fillet radius: "+fmt(filR),"val");
        step=0; ask(KPickOne,"Select first line",{"Radius","Polyline"}); return;
    }
    if(cmd=="ZOOM"&&step==11){
        if(v<=0){ err("Height must be positive."); reask(); return; }
        cv->pushPrev(); cv->animateTo(pts[0],cv->height()/v); finish(); return;
    }
    if(cmd=="GRID"){ if(v<=0){err("Spacing must be positive.");reask();return;}
        gridSp=v; echo("Grid spacing = "+fmt(v),"val"); mutate(); finish(); return; }
    if(cmd=="SNAP"){ if(v<=0){err("Spacing must be positive.");reask();return;}
        snapSp=v; echo("Snap spacing = "+fmt(v),"val"); mutate(); finish(); return; }
    if(cmd=="ORTHO"){ orthoOn=(v!=0); echo(QString("Ortho %1").arg(orthoOn?"ON":"OFF"),"val"); syncUi(); finish(); return; }
    if(cmd=="DIMSCALE"){ if(v<=0){err("Scale must be positive.");reask();return;}
        dimScale=v; echo("DIMSCALE = "+fmt(v),"val"); finish(); return; }
    if(cmd=="PICKSTYLE"){ pickstyle=(v!=0)?1:0; echo("PICKSTYLE = "+QString::number(pickstyle),"val"); finish(); return; }
    if(cmd=="UNDO"){ undo(qBound(1,(int)std::round(v),100)); finish(); return; }
    if(cmd=="DELAY"){ finish(); QTimer::singleShot(qBound(0,(int)v,60000),this,[this](){ pump(); }); return; }
    err("A value is not valid here."); reask();
}
/* ------------------------- options / strings / enter --------------------- */
void Editor::handleOption(const QString& o){
    QString u=o.toUpper();
    if((cmd=="LINE")&&u=="UNDO"){
        if(sessionIds.size()>=1&&pts.size()>=2){
            quint64 id=sessionIds.takeLast(); QSet<quint64> s{id}; eraseIds(s);
            pts.removeLast(); echo("Segment removed.","dim");
        }
        QStringList oo{"Undo"}; if(pts.size()>=3)oo<<"Close";
        if(pts.isEmpty()){ step=0; ask(KPoint,"Specify first point"); } else ask(KPoint,"Specify next point",oo);
        return;
    }
    if(cmd=="LINE"&&u=="CLOSE"){
        if(pts.size()>=3){ ensureUndo(); Ent e; e.type=Ent::E_LINE; e.layer=doc.curLayer;
            e.color=curColor; e.ltype=curLtype; e.a=pts.last(); e.b=pts.first();
            if(vlen(e.b-e.a)>1e-9){ addEnt(e); mutate(); } finish(); }
        else reask();
        return;
    }
    if(cmd=="PLINE"&&u=="UNDO"){
        if(pts.size()>=2){ pts.removeLast(); echo("Vertex removed.","dim"); }
        QStringList oo{"Undo"}; if(pts.size()>=3)oo<<"Close";
        if(pts.isEmpty()){ step=0; ask(KPoint,"Specify first point"); } else ask(KPoint,"Specify next point",oo);
        return;
    }
    if(cmd=="PLINE"&&u=="CLOSE"){
        if(pts.size()>=3){ ensureUndo(); Ent e; e.type=Ent::E_PLINE; e.layer=doc.curLayer;
            e.color=curColor; e.ltype=curLtype; e.p=pts; e.closed=true; addEnt(e); mutate(); finish(); }
        else reask();
        return;
    }
    if(cmd=="AREA"&&u=="UNDO"){ if(!pts.isEmpty())pts.removeLast(); reask(); return; }
    if(cmd=="CIRCLE"&&u=="3P"){ step=10; pts.clear(); ask(KPoint,"Specify first point on circle"); return; }
    if(cmd=="CIRCLE"&&u=="2P"){ step=20; pts.clear(); ask(KPoint,"Specify first end of diameter"); return; }
    if(cmd=="CIRCLE"&&u=="DIAMETER"){ step=2; ask(KNumber,"Specify diameter",{},"",true); return; }
    if(cmd=="ARC"&&u=="CENTER"){ step=30; pts.clear(); ask(KPoint,"Specify center point"); return; }
    if(cmd=="ARC"&&u=="ANGLE"){ step=33; ask(KNumber,"Specify included angle (degrees, CCW+)"); return; }
    if((cmd=="TRIM"||cmd=="EXTEND")&&u=="UNDO"){
        if(sessionSaved){ restoreSnap(sessionSnap); echo("Restored to start of "+cmd+" session.","dim"); }
        reask(); return;
    }
    if(cmd=="CHAMFER"&&u=="DISTANCE"){ step=10; ask(KNumber,"Specify first chamfer distance",{},fmt(chamD1)); return; }
    if(cmd=="CHAMFER"&&u=="POLYLINE"){ step=20; ask(KPickOne,"Select polyline to chamfer"); return; }
    if(cmd=="FILLET"&&u=="RADIUS"){ step=10; ask(KNumber,"Specify fillet radius",{},fmt(filR)); return; }
    if(cmd=="FILLET"&&u=="POLYLINE"){ step=20; ask(KPickOne,"Select polyline to fillet"); return; }
    if(cmd=="DIMLINEAR"&&u=="HORIZONTAL"){ dimOv=0; reask(); return; }
    if(cmd=="DIMLINEAR"&&u=="VERTICAL"){ dimOv=1; reask(); return; }
    if(cmd=="DIMLINEAR"&&u=="ALIGNED"){ dimOv=2; reask(); return; }
    if(cmd=="MIRROR"&&u=="YES"||cmd=="MIRROR"&&u=="NO"){
        bool del=(u=="YES"); ensureUndo();
        QVector<Ent> copies;
        for(auto id:sel){ int i=doc.idx(id); if(i>=0) copies.append(doc.ents[i].mirrored(pts[0],pts[1])); }
        if(del) eraseIds(sel);
        for(auto& e:copies){ e.id=0; addEnt(e); }
        mutate(); echo(QString::number(copies.size())+" mirrored"+(del?" (sources deleted)":""),"val");
        finish(); return;
    }
    if(cmd=="ZOOM"){
        cv->pushPrev();
        if(u=="ALL"){ cv->zoomExtents(true,1.15); finish(); return; }
        if(u=="EXTENTS"){ cv->zoomExtents(); finish(); return; }
        if(u=="PREVIOUS"){ cv->zoomPrev(); finish(); return; }
        if(u=="IN"){ cv->zoomAt(2,QPointF(cv->width()/2.0,cv->height()/2.0)); finish(); return; }
        if(u=="OUT"){ cv->zoomAt(0.5,QPointF(cv->width()/2.0,cv->height()/2.0)); finish(); return; }
        if(u=="CENTER"){ step=10; pts.clear(); ask(KPoint,"Specify center point"); return; }
        if(u=="SCALE"){ step=20; ask(KString,"Enter scale factor (nX)"); return; }
        if(u=="WINDOW"){ step=0; pts.clear(); ask(KPoint,"Specify first corner"); return; }
    }
    if(cmd=="VIEW"){
        s1=u;
        if(u=="?"){ viewCmdList(); finish(); return; }
        step=1; ask(KString,"Enter view name"); return;
    }
    if(cmd=="GRID"||cmd=="SNAP"||cmd=="ORTHO"){
        bool on=(u=="ON");
        if(cmd=="GRID")gridOn=on; else if(cmd=="SNAP")snapOn=on; else orthoOn=on;
        echo(cmd+" "+(on?"ON":"OFF"),"val"); cv->invalidate(); syncUi(); finish(); return;
    }
    if(cmd=="CHPROP"){
        if(u=="COLOR"){ step=10; ask(KString,"New color (1-255, name, or BYLAYER)"); return; }
        if(u=="LAYER"){ step=11; ask(KString,"New layer name"); return; }
        if(u=="LTYPE"){ step=12; ask(KString,"New linetype (BYLAYER/CONTINUOUS/DASHED/CENTER/DOTTED)"); return; }
    }
    if((cmd=="GROUP"||cmd=="UNGROUP")&&u=="?"){
        if(doc.groups.isEmpty()) echo("No groups defined.","dim");
        for(auto it=doc.groups.begin();it!=doc.groups.end();++it)
            echo("  "+it.key()+" : "+QString::number(it->size())+" objects","val");
        finish(); return;
    }
    reask();
}
void Editor::handleString(const QString& s){
    QString t=s;
    if(t.startsWith('"')&&t.endsWith('"')&&t.size()>=2) t=t.mid(1,t.size()-2);
    if(cmd=="TEXT"&&step==3){
        if(t.isEmpty()){ err("No text entered."); cancel(false); return; }
        ensureUndo(); Ent e; e.type=Ent::E_TEXT; e.layer=doc.curLayer; e.color=curColor; e.ltype=curLtype;
        e.a=pts[0]; e.h=defTextH; e.rot=rad(s1.toDouble()); e.text=t;
        addEnt(e); mutate(); finish(); return;
    }
    if(cmd=="GROUP"){ s1=t.toUpper();
        if(sel.isEmpty()) ask(KSelect,"Select objects for group "+s1);
        else postSelection();
        return; }
    if(cmd=="UNGROUP"){
        QString n=t.toUpper();
        if(!doc.groups.contains(n)){ err("Group "+n+" not found."); finish(); return; }
        pushUndo(); doc.groups.remove(n); mutate();
        echo("Group "+n+" dissolved.","ok"); finish(); return;
    }
    if(cmd=="VIEW"&&step==1){
        QString n=t.toUpper();
        if(n.isEmpty()){ err("Name required."); reask(); return; }
        if(s1=="SAVE"){ View v; v.name=n; v.c=cv->center; v.s=cv->scale;
            doc.views[n]=v; echo("View "+n+" saved.","ok"); syncUi(); finish(); return; }
        if(s1=="RESTORE"){
            if(!doc.views.contains(n)){ err("View "+n+" not found."); finish(); return; }
            cv->pushPrev(); View v=doc.views[n]; cv->animateTo(v.c,v.s);
            echo("View "+n+" restored.","ok"); finish(); return; }
        if(s1=="DELETE"){
            if(!doc.views.contains(n)){ err("View "+n+" not found."); finish(); return; }
            doc.views.remove(n); echo("View "+n+" deleted.","ok"); syncUi(); finish(); return; }
        finish(); return;
    }
    if(cmd=="ZOOM"&&step==20){
        QString n=t; bool ok; double f;
        if(n.endsWith('x',Qt::CaseInsensitive)) f=n.left(n.size()-1).toDouble(&ok);
        else f=n.toDouble(&ok);
        if(!ok||f<=0){ err("Invalid scale factor."); reask(); return; }
        cv->pushPrev(); cv->zoomAt(f,QPointF(cv->width()/2.0,cv->height()/2.0)); finish(); return;
    }
    if(cmd=="COLOR"){
        int c; if(!parseColor(t,c)){ err("Invalid color."); reask(); return; }
        curColor=c; echo("Current color: "+colorName(c),"val"); syncUi(); finish(); return;
    }
    if(cmd=="LINETYPE"){
        if(t=="?"){ for(auto& n:ltypeNames()) echo("  "+n,"val"); finish(); return; }
        QString lt; if(!parseLtype(t,lt)){ err("Invalid linetype."); reask(); return; }
        curLtype=lt; echo("Current linetype: "+(lt.isEmpty()?"BYLAYER":lt),"val"); syncUi(); finish(); return;
    }
    if(cmd=="CHPROP"&&step==10){
        int c; if(!parseColor(t,c)){ err("Invalid color."); reask(); return; }
        ensureUndo(); for(auto id:sel){ int i=doc.idx(id); if(i>=0)doc.ents[i].color=c; }
        mutate(); step=1; ask(KAny,"Change property",{"Color","Layer","LType"}); return;
    }
    if(cmd=="CHPROP"&&step==11){
        QString n=t; if(!doc.layers.contains(n)){ err("Layer "+n+" does not exist (use LAYER)."); reask(); return; }
        ensureUndo(); for(auto id:sel){ int i=doc.idx(id); if(i>=0)doc.ents[i].layer=n; }
        mutate(); step=1; ask(KAny,"Change property",{"Color","Layer","LType"}); return;
    }
    if(cmd=="CHPROP"&&step==12){
        QString lt; if(!parseLtype(t,lt)){ err("Invalid linetype."); reask(); return; }
        ensureUndo(); for(auto id:sel){ int i=doc.idx(id); if(i>=0)doc.ents[i].ltype=lt; }
        mutate(); step=1; ask(KAny,"Change property",{"Color","Layer","LType"}); return;
    }
    if(cmd=="OSNAP"){
        QString u=t.toUpper();
        if(u=="NONE"||u=="OFF"){ for(int i=0;i<OS_COUNT;++i)osMode[i]=false; osnapOn=false; }
        else {
            QStringList parts=u.split(',',SkipEmpty);
            static QMap<QString,int> m={{"END",OS_END},{"MID",OS_MID},{"CEN",OS_CEN},{"QUA",OS_QUA},
                {"NOD",OS_NOD},{"INT",OS_INT},{"NEA",OS_NEA},{"GRID",OS_GRID}};
            for(int i=0;i<OS_COUNT;++i)osMode[i]=false;
            for(auto& p:parts){ QString k=p.trimmed().left(3); if(m.contains(k))osMode[m[k]]=true; }
            osnapOn=true;
        }
        QStringList on; for(int i=0;i<OS_COUNT;++i)if(osMode[i])on<<osNames[i];
        echo("Running osnaps: "+(on.isEmpty()?"none":on.join(", ")),"val"); syncUi(); return;
    }
    if(cmd=="LAYER"){
        QStringList p=tokenize(t.toUpper());
        QString op=p.value(0),arg=p.value(1);
        if(op=="?"){ for(auto it=doc.layers.begin();it!=doc.layers.end();++it)
            echo(QString("  %1  color %2  %3  %4").arg(it.key(),-12).arg(aciName(it->color),-9)
                 .arg(it->ltype,-10).arg(it->on?"ON":"OFF"),"val"); return; }
        if(op=="S"||op=="M"){
            if(arg.isEmpty()){ err("Layer name required."); return; }
            if(!doc.layers.contains(arg)){ if(op=="M")doc.layers[arg]=Layer(); else { err("Layer not found."); return; } }
            setLayerCurrent(arg); echo("Current layer: "+arg,"val"); return; }
        if(op=="N"){ if(arg.isEmpty()){err("Name required.");return;}
            if(doc.layers.contains(arg))err("Layer exists."); else { doc.layers[arg]=Layer(); mutate(); echo("Layer "+arg+" created.","ok"); } return; }
        if(op=="ON"||op=="OFF"){ if(!doc.layers.contains(arg)){err("Layer not found.");return;}
            doc.layers[arg].on=(op=="ON"); mutate(); return; }
        err("LAYER options: ? / S name / M name / N name / ON name / OFF name (or open the dialog).");
        return;
    }
    reask();
}
bool Editor::parseColor(const QString& s,int& c){
    QString t=s.toUpper().trimmed();
    if(t=="BYLAYER"||t=="BYBLOCK"){ c=256; return true; }
    bool ok; int v=t.toInt(&ok);
    if(ok&&v>=1&&v<=255){ c=v; return true; }
    static QMap<QString,int> names={{"RED",1},{"YELLOW",2},{"GREEN",3},{"CYAN",4},{"BLUE",5},
        {"MAGENTA",6},{"WHITE",7},{"GRAY",8},{"GREY",8},{"LIGHTGRAY",9},{"ORANGE",30}};
    if(names.contains(t)){ c=names[t]; return true; }
    return false;
}
bool Editor::parseLtype(const QString& s,QString& lt){
    QString t=s.toUpper().trimmed();
    if(t=="BYLAYER"){ lt=""; return true; }
    if(ltypeNames().contains(t)){ lt=t=="CONTINUOUS"?"":t; return true; }
    return false;
}
void Editor::setLayerCurrent(const QString& n){
    if(doc.layers.contains(n)){ doc.curLayer=n; syncUi(); }
}
void Editor::viewCmdList(){
    if(doc.views.isEmpty()){ echo("No named views. Use VIEW S to save one.","dim"); return; }
    for(auto it=doc.views.begin();it!=doc.views.end();++it)
        echo("  "+it.key()+"  center "+fmtPt(it->c)+"  scale "+fmt(it->s),"val");
}
void Editor::feedEnter(){
    if(kind==KIdle){ repeatLast(); return; }
    if(kind==KSelect){ postSelection(); return; }
    if(kind==KTrimPick||kind==KPickOne){ finish(); return; }
    if(kind==KPan){ finish(); return; }
    if(kind==KNumber){
        if(!def.isEmpty()){ bool ok; double v=def.toDouble(&ok); if(ok){ applyValue(v); return; } }
        err("A value is required."); reask(); return;
    }
    if(kind==KString){
        if(!def.isEmpty()){ handleString(def); return; }
        if(cmd=="TEXT"){ err("No text entered."); cancel(false); return; }
        err("A name is required."); reask(); return;
    }
    if(kind==KAny){
        if(!def.isEmpty()){
            for(const QString& o:opts) if(o.compare(def,Qt::CaseInsensitive)==0){ handleOption(o); return; }
            bool ok; double v=def.toDouble(&ok); if(ok){ applyValue(v); return; }
        }
        finish(); return;
    }
    if(kind==KPoint){
        if(cmd=="LINE"){ finish(); return; }
        if(cmd=="PLINE"){
            if(pts.size()>=2){ ensureUndo(); Ent e; e.type=Ent::E_PLINE; e.layer=doc.curLayer;
                e.color=curColor; e.ltype=curLtype; e.p=pts; addEnt(e); mutate(); }
            finish(); return;
        }
        if(cmd=="AREA"){
            if(pts.size()<3){ err("At least 3 points required."); cancel(false); return; }
            double a=0,per=0; int n=pts.size();
            for(int i=0;i<n;++i){ QPointF p=pts[i],q=pts[(i+1)%n];
                a+=p.x()*q.y()-q.x()*p.y(); per+=vlen(q-p); }
            echo("Area = "+fmt(std::fabs(a)/2)+"   Perimeter = "+fmt(per),"val");
            finish(); return;
        }
        if(cmd=="COPY"){ finish(); return; }
        if(cmd=="ZOOM"){ if(pts.isEmpty()){ cv->pushPrev(); cv->zoomExtents(); } finish(); return; }
        if(!def.isEmpty()){ feedText(def); return; }
        finish(); return;
    }
    finish();
}
/* ------------------------- picks (single object) ------------------------- */
void Editor::feedPick(quint64 id,QPointF at,bool shift){
    if(kind==KTrimPick){
        applyTrim(id,at,shift);
        return;
    }
    if(kind!=KPickOne) return;
    const Ent* e=doc.find(id);
    if(!e){ reask(); return; }
    if(cmd=="OFFSET"&&step==1){
        if(e->type==Ent::E_POINT||e->type==Ent::E_TEXT||e->type==Ent::E_DIM){
            err("Cannot offset this object type."); reask(); return; }
        pickId1=id; step=2; ask(KPoint,"Specify point on side to offset"); return;
    }
    if((cmd=="CHAMFER"||cmd=="FILLET")&&step==0){
        if(e->type!=Ent::E_LINE){ err("A line is required (or choose Polyline)."); reask(); return; }
        pickId1=id; pickAt1=at; step=1; ask(KPickOne,"Select second line"); return;
    }
    if((cmd=="CHAMFER"||cmd=="FILLET")&&step==1){
        if(e->type!=Ent::E_LINE){ err("A line is required."); reask(); return; }
        if(id==pickId1){ err("Select a different line."); reask(); return; }
        bool ok = cmd=="CHAMFER" ? chamferLines(pickId1,pickAt1,id,at) : filletLines(pickId1,pickAt1,id,at);
        if(ok) finish(); else reask();
        return;
    }
    if((cmd=="CHAMFER"||cmd=="FILLET")&&step==20){
        if(e->type!=Ent::E_PLINE){ err("A polyline is required."); reask(); return; }
        cornerPline(id,cmd=="FILLET"); finish(); return;
    }
    reask();
}
/* ------------------------- trim / extend --------------------------------- */
struct Prim { int k; QPointF a,b,c; double r,a0,a1; }; // 0 line 1 circle 2 arc(as circle+domain)
static QVector<Prim> primsOf(const Ent& e){
    QVector<Prim> out;
    switch(e.type){
    case Ent::E_LINE: out.append(Prim{0,e.a,e.b,QPointF(),0,0,0}); break;
    case Ent::E_CIRCLE: out.append(Prim{1,QPointF(),QPointF(),e.c,e.r,0,0}); break;
    case Ent::E_ARC: out.append(Prim{2,QPointF(),QPointF(),e.c,e.r,e.a0,e.a1}); break;
    case Ent::E_PLINE:{ int n=e.p.size(),m=e.closed?n:n-1;
        for(int i=0;i<m;++i) out.append(Prim{0,e.p[i],e.p[(i+1)%n],QPointF(),0,0,0}); break; }
    case Ent::E_DIM:{ DimGeom g=dimGeom(e);
        for(auto&L:g.lines) out.append(Prim{0,L.first,L.second,QPointF(),0,0,0}); break; }
    default: break; }
    return out;
}
static bool entContains(const Ent& e,QPointF p){
    const double eps=1e-6;
    switch(e.type){
    case Ent::E_LINE:{ double t; return distToSeg(p,e.a,e.b,nullptr,&t)<=eps; }
    case Ent::E_CIRCLE: return std::fabs(vlen(p-e.c)-e.r)<=eps;
    case Ent::E_ARC:{ if(std::fabs(vlen(p-e.c)-e.r)>eps) return false;
        double th=normAng(std::atan2(p.y()-e.c.y(),p.x()-e.c.x()));
        return normAng(th-e.a0)<=sweepOf(e.a0,e.a1)+1e-9; }
    case Ent::E_PLINE:{ int n=e.p.size(),m=e.closed?n:n-1;
        for(int i=0;i<m;++i){ double t; if(distToSeg(p,e.p[i],e.p[(i+1)%n],nullptr,&t)<=eps) return true; }
        return false; }
    case Ent::E_DIM:{ DimGeom g=dimGeom(e);
        for(auto&L:g.lines){ double t; if(distToSeg(p,L.first,L.second,nullptr,&t)<=eps) return true; }
        return false; }
    default: return false;
    }
}
static double paramOf(const Ent& e,QPointF p){
    switch(e.type){
    case Ent::E_LINE:{ QPointF d=e.b-e.a; return vdot(p-e.a,d)/std::max(1e-24,vdot(d,d)); }
    case Ent::E_CIRCLE: return normAng(std::atan2(p.y()-e.c.y(),p.x()-e.c.x()));
    case Ent::E_ARC:{ double th=normAng(std::atan2(p.y()-e.c.y(),p.x()-e.c.x()));
        return normAng(th-e.a0)/sweepOf(e.a0,e.a1); }
    case Ent::E_PLINE:{ int n=e.p.size(),m=e.closed?n:n-1; double best=1e300,bp=0;
        for(int i=0;i<m;++i){ QPointF c; double t; double d=distToSeg(p,e.p[i],e.p[(i+1)%n],&c,&t);
            if(d<best){best=d;bp=i+t;} } return bp; }
    default: return 0;
    }
}
static QPointF pointAtParam(const Ent& e,double t){
    switch(e.type){
    case Ent::E_LINE: return e.a+(e.b-e.a)*t;
    case Ent::E_CIRCLE: return e.c+QPointF(std::cos(t),std::sin(t))*e.r;
    case Ent::E_ARC:{ double th=e.a0+sweepOf(e.a0,e.a1)*t;
        return e.c+QPointF(std::cos(th),std::sin(th))*e.r; }
    case Ent::E_PLINE:{ int n=e.p.size(),ns=e.closed?n:n-1;
        double w=t; if(e.closed){ while(w<0)w+=ns; while(w>=ns)w-=ns; }
        w=qBound(0.0,w,(double)ns);
        int i=qBound(0,(int)std::floor(w),ns-1); double f=w-i;
        return e.p[i]+(e.p[(i+1)%n]-e.p[i])*f; }
    default: return QPointF();
    }
}
static Ent plinePiece(const Ent& e,double from,double to){
    Ent out=e; out.id=0; out.closed=false; out.p.clear();
    int n=e.p.size();
    out.p.append(pointAtParam(e,from));
    for(int k=(int)std::ceil(from+1e-7);k<(int)std::floor(to-1e-7)+1;++k){
        if(k>from+1e-7&&k<to-1e-7) out.p.append(e.p[((k%n)+n)%n]);
    }
    out.p.append(pointAtParam(e,to));
    return out;
}
TrimResult Editor::computeTrim(const Ent& target,const QVector<const Ent*>& edges,QPointF pick,bool extend){
    TrimResult R;
    if(target.type!=Ent::E_LINE&&target.type!=Ent::E_CIRCLE&&target.type!=Ent::E_ARC&&target.type!=Ent::E_PLINE){
        R.msg="Cannot "+QString(extend?"extend":"trim")+" this object type."; return R; }
    QVector<Prim> tp=primsOf(target);
    QVector<double> params;
    for(const Ent* ed2:edges){
        if(ed2->id==target.id) continue;
        QVector<Prim> ep=primsOf(*ed2);
        for(auto& x:tp) for(auto& y:ep){
            QVector<QPointF> ips;
            if(x.k==0&&y.k==0){ double t,u; if(lineLine(x.a,x.b,y.a,y.b,t,u)) ips<<x.a+(x.b-x.a)*t; }
            else if(x.k==0||y.k==0){
                const Prim&L=x.k==0?x:y; const Prim&C=x.k==0?y:x;
                double t1,t2; int n=lineCircle(L.a,L.b,C.c,C.r,t1,t2);
                if(n>0)ips<<L.a+(L.b-L.a)*t1; if(n>1)ips<<L.a+(L.b-L.a)*t2;
            } else { QPointF p1,p2; int n=circleCircle(x.c,x.r,y.c,y.r,p1,p2);
                if(n>0)ips<<p1; if(n>1)ips<<p2; }
            for(auto& p:ips){
                if(!entContains(target,p)||!entContains(*ed2,p)) continue;
                double t=paramOf(target,p);
                bool dup=false; for(double q:params) if(std::fabs(q-t)<1e-7){dup=true;break;}
                if(!dup) params.append(t);
            }
        }
    }
    std::sort(params.begin(),params.end());
    double tc=paramOf(target,pick);
    if(extend){
        if(target.type==Ent::E_LINE){
            bool atStart=tc<0.5; double bestT=atStart?-1e300:1e300; bool found=false;
            for(double t:params){
                if(atStart&&t<-1e-7&&t>bestT){bestT=t;found=true;}
                if(!atStart&&t>1+1e-7&&t<bestT){bestT=t;found=true;}
            }
            if(!found){ R.msg="No boundary in that direction."; return R; }
            Ent e=target; QPointF oldEnd=atStart?e.a:e.b; QPointF np=pointAtParam(e,bestT);
            if(atStart)e.a=np; else e.b=np;
            R.ok=true; R.parts<<e; R.added<<oldEnd<<np; return R;
        }
        if(target.type==Ent::E_ARC){
            double sw=sweepOf(target.a0,target.a1);
            bool atStart=tc<0.5; double bestS=atStart?-1e300:1e300; double bestTh=0; bool found=false;
            for(double s:params){
                double th=target.a0+s*sw;
                double sn=normAng(th-target.a0);
                double rel = sn<=sw+1e-9 ? s : (sn-2*PI)/sw; // negative side
                if(atStart){ double neg=(sn>sw)?(sn-2*PI)/sw:s-0; if(sn>sw&&neg<0&&neg>bestS){bestS=neg;bestTh=th;found=true;} }
                else { if(sn>sw&&s>1+1e-7&&s<bestS){bestS=s;bestTh=th;found=true;} }
                Q_UNUSED(rel);
            }
            if(!found){ R.msg="No boundary in that direction."; return R; }
            Ent e=target; QPointF oldEnd;
            if(atStart){ oldEnd=pointAtParam(e,0); e.a0=normAng(bestTh); }
            else { oldEnd=pointAtParam(e,1); e.a1=normAng(bestTh); }
            if(sweepOf(e.a0,e.a1)>2*PI-1e-4){ R.msg="Arc would close on itself."; return R; }
            R.ok=true; R.parts<<e; R.added<<oldEnd<<pointAtParam(e,atStart?0:1); return R;
        }
        R.msg="Only lines and arcs can be extended."; return R;
    }
    // ---- trim ----
    if(params.isEmpty()){ R.msg="No cutting intersection found."; return R; }
    auto piece=[&](double t0,double t1)->Ent{
        Ent e=target; e.id=0;
        if(target.type==Ent::E_LINE){ e.a=pointAtParam(target,t0); e.b=pointAtParam(target,t1); }
        else if(target.type==Ent::E_ARC){ double sw=sweepOf(target.a0,target.a1);
            e.a0=normAng(target.a0+t0*sw); e.a1=normAng(target.a0+t1*sw); }
        else if(target.type==Ent::E_PLINE){ e=plinePiece(target,t0,t1); e.id=0; }
        return e;
    };
    auto validLen=[&](const Ent& e){ return e.length()>1e-7; };
    if(target.type==Ent::E_LINE||target.type==Ent::E_ARC){
        double lo=-1e300,hi=1e300; bool hlo=false,hhi=false;
        for(double t:params){ if(t<tc-1e-7){lo=t;hlo=true;} }
        for(double t:params){ if(t>tc+1e-7){hi=t;hhi=true;break;} }
        QVector<Ent> parts;
        if(hlo&&hhi){ Ent p1=piece(0,lo),p2=piece(hi,1);
            if(validLen(p1))parts<<p1; if(validLen(p2))parts<<p2; }
        else if(hhi){ Ent p2=piece(hi,1); if(validLen(p2))parts<<p2; }
        else if(hlo){ Ent p1=piece(0,lo); if(validLen(p1))parts<<p1; }
        if(parts.isEmpty()){ R.msg="Nothing left to trim."; return R; }
        R.ok=true; R.parts=parts;
        double a=hlo?lo:0,b=hhi?hi:1;
        int n=24; for(int i=0;i<=n;++i) R.removed<<pointAtParam(target,a+(b-a)*i/n);
        return R;
    }
    if(target.type==Ent::E_CIRCLE){
        if(params.size()<2){ R.msg="A circle needs at least two cutting points."; return R; }
        double lo=params.last(),hi=params.first(); bool hlo=false,hhi=false;
        for(double t:params){ if(t<tc-1e-7){lo=t;hlo=true;} }
        for(double t:params){ if(t>tc+1e-7){hi=t;hhi=true;break;} }
        if(!hlo)lo=params.last(); if(!hhi)hi=params.first();
        Ent e=target; e.id=0; e.type=Ent::E_ARC; e.a0=hi; e.a1=lo;
        if(sweepOf(e.a0,e.a1)<1e-7){ R.msg="Nothing left to trim."; return R; }
        R.ok=true; R.parts<<e;
        double sw=normAng(hi-lo); if(sw<1e-12)sw=2*PI;
        int n=32; for(int i=0;i<=n;++i){ double th=lo+sw*i/n;
            R.removed<<target.c+QPointF(std::cos(th),std::sin(th))*target.r; }
        return R;
    }
    if(target.type==Ent::E_PLINE){
        int n=target.p.size(),ns=target.closed?n:n-1;
        double lo=-1e300,hi=1e300; bool hlo=false,hhi=false;
        for(double t:params){ if(t<tc-1e-7){lo=t;hlo=true;} }
        for(double t:params){ if(t>tc+1e-7){hi=t;hhi=true;break;} }
        if(target.closed){
            if(params.size()<2){ R.msg="A closed polyline needs two cutting points."; return R; }
            if(!hlo)lo=params.last(); if(!hhi)hi=params.first();
            Ent rem=plinePiece(target,hi,lo+ns); rem.id=0;
            Ent remv=plinePiece(target,lo,hi+(lo>hi?ns:0));
            R.ok=true; R.parts<<rem;
            R.removed=remv.p;
            return R;
        }
        QVector<Ent> parts;
        if(hlo&&hhi){ Ent p1=piece(0,lo),p2=piece(hi,ns);
            if(p1.p.size()>=2&&validLen(p1))parts<<p1; if(p2.p.size()>=2&&validLen(p2))parts<<p2; }
        else if(hhi){ Ent p2=piece(hi,ns); if(p2.p.size()>=2&&validLen(p2))parts<<p2; }
        else if(hlo){ Ent p1=piece(0,lo); if(p1.p.size()>=2&&validLen(p1))parts<<p1; }
        if(parts.isEmpty()){ R.msg="Nothing left to trim."; return R; }
        R.ok=true; R.parts=parts;
        Ent remv=plinePiece(target,hlo?lo:0,hhi?hi:ns);
        R.removed=remv.p;
        return R;
    }
    R.msg="Unsupported object."; return R;
}
void Editor::applyTrim(quint64 id,QPointF at,bool extend){
    int ti=doc.idx(id); if(ti<0){ reask(); return; }
    QVector<const Ent*> edges;
    for(auto eid:edgeIds){ const Ent* e=doc.find(eid); if(e)edges.append(e); }
    bool ext = (cmd=="EXTEND") != extend; // shift flips
    TrimResult R=computeTrim(doc.ents[ti],edges,at,ext);
    if(!R.ok){ err(R.msg); reask(); return; }
    ensureUndo();
    if(!sessionSaved){ sessionSnap=snapDoc(); sessionSaved=true; }
    Ent target=doc.ents[ti];
    QSet<quint64> rm{id}; eraseIds(rm);
    for(auto& e:R.parts){ e.id=0; addEnt(e); }
    mutate();
    echo(ext?"Object extended.":"Object trimmed.","dim");
    reask();
}
/* ------------------------- chamfer / fillet ------------------------------ */
static bool chamferCore(Ent& l1,Ent& l2,QPointF pk1,QPointF pk2,double d1,double d2,
                        QPointF& c1,QPointF& c2,QString& msg){
    double t,u;
    if(!lineLine(l1.a,l1.b,l2.a,l2.b,t,u)){ msg="Lines are parallel."; return false; }
    QPointF P=l1.a+(l1.b-l1.a)*t;
    double tc1=paramOf(l1,pk1),tc2=paramOf(l2,pk2);
    QPointF u1=(tc1<t)?vunit(l1.a-l1.b):vunit(l1.b-l1.a);
    QPointF u2=(tc2<u)?vunit(l2.a-l2.b):vunit(l2.b-l2.a);
    double keep1=(tc1<t?t:1-t)*vlen(l1.b-l1.a);
    double keep2=(tc2<u?u:1-u)*vlen(l2.b-l2.a);
    if(d1>keep1+1e-7||d2>keep2+1e-7){ msg="Chamfer distance is too large for this line."; return false; }
    c1=P+u1*d1; c2=P+u2*d2;
    if(tc1<t)l1.b=c1; else l1.a=c1;
    if(tc2<u)l2.b=c2; else l2.a=c2;
    return true;
}
bool Editor::chamferLines(quint64 id1,QPointF pk1,quint64 id2,QPointF pk2){
    int i1=doc.idx(id1),i2=doc.idx(id2);
    if(i1<0||i2<0){ err("Line no longer exists."); return false; }
    Ent l1=doc.ents[i1],l2=doc.ents[i2]; QPointF c1,c2; QString msg;
    if(!chamferCore(l1,l2,pk1,pk2,chamD1,chamD2,c1,c2,msg)){ err(msg); return false; }
    ensureUndo();
    doc.ents[i1]=l1; doc.ents[i2]=l2;
    if(vlen(c2-c1)>1e-9){ Ent e; e.type=Ent::E_LINE; e.layer=l1.layer; e.color=l1.color; e.ltype=l1.ltype;
        e.a=c1; e.b=c2; addEnt(e); }
    mutate(); echo("Chamfer applied ("+fmt(chamD1)+", "+fmt(chamD2)+").","ok");
    return true;
}
static bool filletCore(Ent& l1,Ent& l2,QPointF pk1,QPointF pk2,double r,
                       QPointF& t1,QPointF& t2,QPointF& cen,double& a0,double& a1,QString& msg){
    double t,u;
    if(!lineLine(l1.a,l1.b,l2.a,l2.b,t,u)){ msg="Lines are parallel."; return false; }
    QPointF P=l1.a+(l1.b-l1.a)*t;
    double tc1=paramOf(l1,pk1),tc2=paramOf(l2,pk2);
    QPointF u1=(tc1<t)?vunit(l1.a-l1.b):vunit(l1.b-l1.a);
    QPointF u2=(tc2<u)?vunit(l2.a-l2.b):vunit(l2.b-l2.a);
    double phi=std::acos(qBound(-1.0,vdot(u1,u2),1.0));
    if(phi<1e-6||PI-phi<1e-6){ msg="Lines are parallel."; return false; }
    double td=r/std::tan(phi/2);
    double keep1=(tc1<t?t:1-t)*vlen(l1.b-l1.a);
    double keep2=(tc2<u?u:1-u)*vlen(l2.b-l2.a);
    if(td>keep1+1e-7||td>keep2+1e-7){ msg="Fillet radius is too large for this line."; return false; }
    t1=P+u1*td; t2=P+u2*td;
    cen=P+vunit(u1+u2)*(r/std::sin(phi/2));
    double g1=normAng(std::atan2(t1.y()-cen.y(),t1.x()-cen.x()));
    double g2=normAng(std::atan2(t2.y()-cen.y(),t2.x()-cen.x()));
    if(sweepOf(g1,g2)<=PI){ a0=g1;a1=g2; } else { a0=g2;a1=g1; }
    if(tc1<t)l1.b=t1; else l1.a=t1;
    if(tc2<u)l2.b=t2; else l2.a=t2;
    return true;
}
bool Editor::filletLines(quint64 id1,QPointF pk1,quint64 id2,QPointF pk2){
    int i1=doc.idx(id1),i2=doc.idx(id2);
    if(i1<0||i2<0){ err("Line no longer exists."); return false; }
    Ent l1=doc.ents[i1],l2=doc.ents[i2];
    if(filR<1e-9){ return chamferLines(id1,pk1,id2,pk2); } // radius 0 = corner (uses cham distances? use 0)
    QPointF t1,t2,cen; double a0,a1; QString msg;
    if(!filletCore(l1,l2,pk1,pk2,filR,t1,t2,cen,a0,a1,msg)){ err(msg); return false; }
    ensureUndo();
    doc.ents[i1]=l1; doc.ents[i2]=l2;
    Ent e; e.type=Ent::E_ARC; e.layer=l1.layer; e.color=l1.color; e.ltype=l1.ltype;
    e.c=cen; e.r=filR; e.a0=a0; e.a1=a1; addEnt(e);
    mutate(); echo("Fillet applied (R "+fmt(filR)+").","ok");
    return true;
}
void Editor::cornerPline(quint64 id,bool fillet){
    int i=doc.idx(id); if(i<0) return;
    Ent e=doc.ents[i];
    int n=e.p.size(); if(n<3){ err("Polyline needs at least 3 vertices."); return; }
    int corners=e.closed?n:n-2;
    QVector<double> dIn(n,0),dOut(n,0);
    double d1=fillet?0:chamD1, d2=fillet?0:chamD2;
    QVector<double> td(n,0);
    for(int c=0;c<corners;++c){
        int ci=e.closed?c:c+1;
        QPointF corner=e.p[ci];
        QPointF prev=e.p[(ci-1+n)%n],next=e.p[(ci+1)%n];
        QPointF up=vunit(prev-corner),un=vunit(next-corner);
        double phi=std::acos(qBound(-1.0,vdot(up,un),1.0));
        if(phi<1e-6||PI-phi<1e-6) continue;
        if(fillet){ double t=filR/std::tan(phi/2); td[ci]=t; dIn[ci]=t; dOut[ci]=t; }
        else { dIn[ci]=d1; dOut[ci]=d2; }
    }
    // validate per edge
    int m=e.closed?n:n-1;
    for(int s=0;s<m;++s){
        int a=s,b=(s+1)%n;
        double len=vlen(e.p[b]-e.p[a]);
        double need=dOut[a]+dIn[b];
        if(need>len+1e-7){
            if(dOut[a]>0){ dIn[a]=0;dOut[a]=0;td[a]=0; }
            if(dOut[b]>0){ dIn[b]=0;dOut[b]=0;td[b]=0; }
        }
    }
    QVector<QPointF> np; int done=0,skip=0;
    for(int vi=0;vi<n;++vi){
        bool isCorner = e.closed || (vi>0&&vi<n-1);
        if(!isCorner||dIn[vi]+dOut[vi]<1e-9){ np.append(e.p[vi]); if(isCorner)skip++; continue; }
        QPointF corner=e.p[vi];
        QPointF up=vunit(e.p[(vi-1+n)%n]-corner),un=vunit(e.p[(vi+1)%n]-corner);
        QPointF tin=corner+up*dIn[vi],tout=corner+un*dOut[vi];
        if(fillet&&td[vi]>1e-9){
            double phi=std::acos(qBound(-1.0,vdot(up,un),1.0));
            QPointF cen=corner+vunit(up+un)*(filR/std::sin(phi/2));
            double g1=normAng(std::atan2(tin.y()-cen.y(),tin.x()-cen.x()));
            double g2=normAng(std::atan2(tout.y()-cen.y(),tout.x()-cen.x()));
            double sw=sweepOf(g1,g2); bool rev=false;
            if(sw>PI){ sw=2*PI-sw; rev=true; }
            int segs=std::max(4,(int)std::ceil(sw/0.15));
            np.append(tin);
            for(int k=1;k<segs;++k){
                double th=rev? g1-sw*k/segs : g1+sw*k/segs;
                np.append(cen+QPointF(std::cos(th),std::sin(th))*filR);
            }
            np.append(tout);
        } else {
            np.append(tin); np.append(tout);
        }
        done++;
    }
    if(done==0){ err("No corner could be "+QString(fillet?"filleted":"chamfered")+" (distances too large)."); return; }
    ensureUndo(); doc.ents[i].p=np; mutate();
    echo(QString("%1 corners %2%3").arg(done).arg(fillet?"filleted":"chamfered")
         .arg(skip>0?QString(", %1 skipped").arg(skip):""),"ok");
}
/* ------------------------- offset / explode / list ----------------------- */
bool Editor::offsetEnt(const Ent& e,double d,QPointF side,Ent& out){
    out=e; out.id=0;
    if(e.type==Ent::E_LINE){
        QPointF u=vunit(e.b-e.a); if(vlen(u)<1e-9) return false;
        QPointF nrm=vperp(u);
        double s=vdot(side-e.a,nrm)>=0?1:-1;
        out.a=e.a+nrm*(d*s); out.b=e.b+nrm*(d*s); return true;
    }
    if(e.type==Ent::E_CIRCLE||e.type==Ent::E_ARC){
        double r2=vlen(side-e.c)>e.r? e.r+d : e.r-d;
        if(r2<=1e-7) return false;
        out.r=r2; return true;
    }
    if(e.type==Ent::E_PLINE){
        int n=e.p.size(); if(n<2) return false;
        int ns=e.closed?n:n-1;
        // side sign from nearest segment
        double best=1e300; int bj=0; double bs=1;
        struct OL{QPointF a,b;}; QVector<OL> ols;
        for(int i=0;i<ns;++i){
            QPointF u=vunit(e.p[(i+1)%n]-e.p[i]); QPointF nrm=vperp(u);
            double dd=distToSeg(side,e.p[i],e.p[(i+1)%n]);
            double s=vdot(side-e.p[i],nrm)>=0?1:-1;
            if(dd<best){best=dd;bj=i;bs=s;}
            ols.append(OL{e.p[i]+nrm*(d*s),e.p[(i+1)%n]+nrm*(d*s)});
        }
        Q_UNUSED(bj);
        QVector<QPointF> np;
        auto isect=[&](const OL&x,const OL&y,QPointF def)->QPointF{
            double t,u; if(lineLine(x.a,x.b,y.a,y.b,t,u)) return x.a+(x.b-x.a)*t; return def; };
        if(e.closed){
            for(int i=0;i<n;++i)
                np.append(isect(ols[(i-1+ns)%ns],ols[i],(ols[(i-1+ns)%ns].b+ols[i].a)/2));
        } else {
            np.append(ols[0].a);
            for(int i=1;i<ns;++i) np.append(isect(ols[i-1],ols[i],(ols[i-1].b+ols[i].a)/2));
            np.append(ols.last().b);
        }
        out.p=np; return true;
    }
    return false;
}
void Editor::explodeSel(){
    ensureUndo();
    QSet<quint64> rm; QVector<Ent> parts; int n=0,skip=0;
    for(auto id:sel){
        const Ent* e=doc.find(id); if(!e) continue;
        if(e->type==Ent::E_PLINE){
            int m=e->p.size(),segs=e->closed?m:m-1;
            for(int i=0;i<segs;++i){ Ent x; x.type=Ent::E_LINE; x.layer=e->layer; x.color=e->color; x.ltype=e->ltype;
                x.a=e->p[i]; x.b=e->p[(i+1)%m]; if(vlen(x.b-x.a)>1e-9)parts<<x; }
            rm.insert(id); n++;
        } else if(e->type==Ent::E_DIM){
            DimGeom g=dimGeom(*e);
            for(auto&L:g.lines){ Ent x; x.type=Ent::E_LINE; x.layer=e->layer;x.color=e->color;x.ltype=e->ltype;
                x.a=L.first;x.b=L.second; parts<<x; }
            for(auto&ar:g.arrows){ Ent x; x.type=Ent::E_PLINE; x.layer=e->layer;x.color=e->color;x.ltype=e->ltype;
                x.closed=true; for(auto&p:ar)x.p<<p; parts<<x; }
            Ent t; t.type=Ent::E_TEXT; t.layer=e->layer;t.color=e->color;t.ltype=e->ltype;
            t.a=g.textPos; t.h=e->h; t.rot=g.textAng; t.text=g.text; parts<<t;
            rm.insert(id); n++;
        } else skip++;
    }
    eraseIds(rm);
    for(auto& e:parts){ e.id=0; addEnt(e); }
    mutate();
    echo(QString("%1 exploded%2").arg(n).arg(skip>0?QString(", %1 not explodable").arg(skip):""),"val");
}
void Editor::listSel(){
    for(auto id:sel){
        const Ent* e=doc.find(id); if(!e) continue;
        static const char* tn[]={"LINE","CIRCLE","ARC","POLYLINE","POINT","TEXT","DIMENSION"};
        echo(QString("%1  handle %2  layer %3  color %4  ltype %5")
             .arg(tn[e->type],-9).arg(QString::number(e->id,16))
             .arg(e->layer,-8).arg(colorName(e->color==-1?256:e->color))
             .arg(e->ltype.isEmpty()?"BYLAYER":e->ltype),"cmd");
        switch(e->type){
        case Ent::E_LINE: echo("   from "+fmtPt(e->a)+"  to "+fmtPt(e->b)+
            "   length "+fmt(e->length())+"   angle "+fmt2(deg(normAng(std::atan2(e->b.y()-e->a.y(),e->b.x()-e->a.x()))))+"°"); break;
        case Ent::E_CIRCLE: echo("   center "+fmtPt(e->c)+"  radius "+fmt(e->r)+
            "   circumference "+fmt(e->length())+"   area "+fmt(PI*e->r*e->r)); break;
        case Ent::E_ARC: echo("   center "+fmtPt(e->c)+"  radius "+fmt(e->r)+
            "   start "+fmt2(deg(e->a0))+"°  end "+fmt2(deg(e->a1))+"°   length "+fmt(e->length())); break;
        case Ent::E_PLINE:{ QString s="   "+QString::number(e->p.size())+" vertices"+(e->closed?"  CLOSED":"  open")+
            "   length "+fmt(e->length());
            if(e->closed&&e->p.size()>=3){ double a=0; int n=e->p.size();
                for(int i=0;i<n;++i){QPointF p=e->p[i],q=e->p[(i+1)%n];a+=p.x()*q.y()-q.x()*p.y();}
                s+="   area "+fmt(std::fabs(a)/2); }
            echo(s); break; }
        case Ent::E_POINT: echo("   at "+fmtPt(e->a)); break;
        case Ent::E_TEXT: echo("   at "+fmtPt(e->a)+"  height "+fmt(e->h)+"  rot "+fmt2(deg(e->rot))+"°  \""+e->text+"\""); break;
        case Ent::E_DIM: echo("   "+QString(e->dimStyle==0?"horizontal":e->dimStyle==1?"vertical":"aligned")+
            "   measurement "+dimGeom(*e).text); break;
        }
        for(auto it=doc.groups.begin();it!=doc.groups.end();++it)
            if(it->contains(id)) echo("   member of group "+it.key(),"dim");
    }
}
/* ------------------------- grips ----------------------------------------- */
void Editor::clearHot(){ hotGrip=-1; hotEnt=0; hotValid=false; }
bool Editor::gripAt(QPointF sp){
    if(sel.isEmpty()) return false;
    for(auto id:sel){
        const Ent* e=doc.find(id); if(!e) continue;
        QVector<Grip> gs=e->grips();
        for(int i=0;i<gs.size();++i){
            if(vlen(cv->w2s(gs[i].p)-sp)<=6.0){
                hotEnt=id; hotGrip=i; hotOrig=gs[i].p; hotValid=true;
                hotPreview=*e;
                echo("STRETCH — click to place grip (Esc to release)","dim");
                cv->update(); return true;
            }
        }
    }
    return false;
}
void Editor::commitGrip(QPointF p){
    int i=doc.idx(hotEnt);
    if(i>=0&&hotGrip>=0){
        pushUndo();
        Ent e=doc.ents[i]; e.applyGrip(hotGrip,p); doc.ents[i]=e;
        mutate();
    }
    clearHot(); cv->update();
}
/* ------------------------- clipboard / files ----------------------------- */
void Editor::copyClip(){
    QVector<Ent> es; for(auto id:sel){ const Ent* e=doc.find(id); if(e)es.append(*e); }
    if(es.isEmpty()){ err("Nothing selected."); return; }
    QApplication::clipboard()->setText("MINICAD14-CLIP\n"+writeEntitiesDxf(es));
    echo(QString::number(es.size())+" objects copied to clipboard.","ok");
}
void Editor::pasteClip(QPointF at){
    QString cb=QApplication::clipboard()->text();
    if(!cb.startsWith("MINICAD14-CLIP")){ err("Clipboard has no MiniCAD objects."); return; }
    QString frag=cb.mid(cb.indexOf('\n')+1);
    QString full="0\nSECTION\n2\nENTITIES\n"+frag+"0\nENDSEC\n0\nEOF\n";
    Doc tmp; QString e; int skip=0;
    if(!readDxf(full,tmp,e,skip)){ err("Clipboard parse failed: "+e); return; }
    if(tmp.ents.isEmpty()){ err("Nothing to paste."); return; }
    QRectF b; for(auto& en:tmp.ents) b=b.united(en.bbox());
    QPointF d=at-b.bottomLeft();
    pushUndo();
    QSet<quint64> news;
    for(auto& en:tmp.ents){ en.id=0; if(!doc.layers.contains(en.layer))doc.layers[en.layer]=tmp.layers.value(en.layer);
        news.insert(addEnt(en.moved(d))); }
    sel=news; mutate();
    echo(QString::number(tmp.ents.size())+" objects pasted.","ok");
}
bool Editor::openFile(QString path){
    QFile f(path);
    if(!f.open(QIODevice::ReadOnly|QIODevice::Text)){ err("Cannot open: "+path); return false; }
    QString content=QString::fromUtf8(f.readAll()); f.close();
    Doc tmp; QString e; int skip=0;
    if(!readDxf(content,tmp,e,skip)){ err("DXF read failed: "+e); return false; }
    doc=tmp; doc.path=QFileInfo(path).absoluteFilePath(); doc.modified=false;
    lastDir=QFileInfo(path).absolutePath();
    undoStack.clear(); redoStack.clear(); sel.clear(); lastSel.clear(); selOrder.clear(); clearHot();
    cv->prevViews.clear();
    cv->zoomExtents(false);
    echo("Opened "+QFileInfo(path).fileName()+": "+QString::number(doc.ents.size())+" entities, "+
         QString::number(doc.layers.size())+" layers"+(skip>0?QString(" (%1 unsupported skipped)").arg(skip):"")+".","ok");
    mutate(); doc.modified=false; syncUi();
    return true;
}
bool Editor::saveFile(QString path){
    QFile f(path);
    if(!f.open(QIODevice::WriteOnly|QIODevice::Text)){ err("Cannot write: "+path); return false; }
    QString dxf=writeDxf().replace("\n","\r\n");
    f.write(dxf.toUtf8()); f.close();
    doc.path=QFileInfo(path).absoluteFilePath(); doc.modified=false;
    lastDir=QFileInfo(path).absolutePath();
    echo("Saved "+QString::number(doc.ents.size())+" entities to "+QFileInfo(path).fileName()+".","ok");
    syncUi(); return true;
}
bool Editor::maybeSave(){
    if(!doc.modified) return true;
    auto r=QMessageBox::question(mw,"MiniCAD R14",
        "Save changes to "+(doc.path.isEmpty()?"the drawing":QFileInfo(doc.path).fileName())+"?",
        QMessageBox::Save|QMessageBox::Discard|QMessageBox::Cancel,QMessageBox::Save);
    if(r==QMessageBox::Cancel) return false;
    if(r==QMessageBox::Discard) return true;
    QString p=doc.path;
    if(p.isEmpty()) p=QFileDialog::getSaveFileName(mw,"Save Drawing As",lastDir,"DXF R12 (*.dxf)");
    if(p.isEmpty()) return false;
    if(!p.endsWith(".dxf",Qt::CaseInsensitive))p+=".dxf";
    return saveFile(p);
}
void Editor::newDrawing(){
    if(!maybeSave()) return;
    doc=Doc(); doc.path.clear(); doc.modified=false;
    undoStack.clear(); redoStack.clear(); sel.clear(); lastSel.clear(); selOrder.clear(); clearHot();
    cv->prevViews.clear(); cv->setView(QPointF(0,0),std::min(cv->width(),cv->height())/240.0);
    mw->newCount++;
    echo("New drawing started.","ok");
    syncUi();
}
void Editor::exportPng(QString path){
    QPixmap pm(cv->size()*2); pm.setDevicePixelRatio(2);
    { QPainter p(&pm); p.setRenderHint(QPainter::Antialiasing); drawScene(p,cv->size()); }
    if(pm.save(path,"PNG")) echo("PNG exported: "+QFileInfo(path).fileName(),"ok");
    else err("PNG export failed.");
}
void Editor::exportSvg(QString path){
    QRectF vr=cv->viewRect();
    double w=cv->width(),h=cv->height();
    QString s;
    s+=QString("<svg xmlns='http://www.w3.org/2000/svg' width='%1' height='%2' viewBox='0 0 %1 %2'>\n").arg(w).arg(h);
    s+="<rect width='100%' height='100%' fill='#0b0e11'/>\n";
    auto S=[&](QPointF p){ return cv->w2s(p); };
    for(auto& e:doc.ents){
        if(!doc.layers.value(e.layer).on) continue;
        QString col=entColor(e).name();
        QString dash;
        QString lt=e.ltype.isEmpty()?doc.layers.value(e.layer).ltype:e.ltype;
        QVector<double> pat=ltypePattern(lt);
        if(!pat.isEmpty()){ QStringList ds; for(double d:pat)ds<<fmt(d); dash=" stroke-dasharray='"+ds.join(",")+"'"; }
        if(e.type==Ent::E_TEXT){
            QPointF sp=S(e.a);
            if(e.h*cv->scale>=2.5)
                s+=QString("<text x='%1' y='%2' font-family='Arial' font-size='%3' fill='%4' transform='rotate(%5 %1 %2)'>%6</text>\n")
                   .arg(sp.x()).arg(sp.y()).arg(e.h*cv->scale).arg(col).arg(-deg(e.rot)).arg(e.text.toHtmlEscaped());
            continue;
        }
        if(e.type==Ent::E_DIM){
            DimGeom g=dimGeom(e);
            for(auto&L:g.lines){ QPointF a=S(L.first),b=S(L.second);
                s+=QString("<line x1='%1' y1='%2' x2='%3' y2='%4' stroke='%5' stroke-width='1'/>\n")
                   .arg(a.x()).arg(a.y()).arg(b.x()).arg(b.y()).arg(col); }
            for(auto&ar:g.arrows){ QStringList pts; for(auto&p:ar){QPointF sp=S(p);pts<<QString("%1,%2").arg(sp.x()).arg(sp.y());}
                s+="<polygon points='"+pts.join(" ")+"' fill='"+col+"'/>\n"; }
            QPointF tp=S(g.textPos);
            s+=QString("<text x='%1' y='%2' font-family='Arial' font-size='%3' fill='%4' transform='rotate(%5 %1 %2)'>%6</text>\n")
               .arg(tp.x()).arg(tp.y()).arg(e.h*cv->scale).arg(col).arg(-deg(g.textAng)).arg(g.text.toHtmlEscaped());
            continue;
        }
        for(auto& pl:e.polys()){
            QStringList pts; for(auto& p:pl){ QPointF sp=S(p); pts<<QString("%1,%2").arg(sp.x()).arg(sp.y()); }
            s+="<polyline points='"+pts.join(" ")+"' fill='none' stroke='"+col+"' stroke-width='1'"+dash+"/>\n";
        }
    }
    s+="</svg>\n";
    QFile f(path);
    if(f.open(QIODevice::WriteOnly|QIODevice::Text)){ f.write(s.toUtf8()); f.close();
        echo("SVG exported: "+QFileInfo(path).fileName(),"ok"); }
    else err("SVG export failed.");
}
/* ------------------------- DXF ------------------------------------------- */
static void dw(QString& s,int code,const QString& v){ s+=QString::number(code)+"\n"+v+"\n"; }
static void dw(QString& s,int code,double v){ dw(s,code,QString::number(v,'f',6)); }
static void dw(QString& s,int code,int v){ dw(s,code,QString::number(v)); }
static void writeOneDxf(QString& s,const Ent& e){
    auto common=[&](const char* type){
        dw(s,0,type); dw(s,8,e.layer);
        if(e.color!=256) dw(s,62,e.color);
        if(!e.ltype.isEmpty()) dw(s,6,e.ltype);
    };
    switch(e.type){
    case Ent::E_LINE: common("LINE"); dw(s,10,e.a.x());dw(s,20,e.a.y());dw(s,11,e.b.x());dw(s,21,e.b.y()); break;
    case Ent::E_CIRCLE: common("CIRCLE"); dw(s,10,e.c.x());dw(s,20,e.c.y());dw(s,40,e.r); break;
    case Ent::E_ARC: common("ARC"); dw(s,10,e.c.x());dw(s,20,e.c.y());dw(s,40,e.r);
        dw(s,50,deg(e.a0)); dw(s,51,deg(e.a1)); break;
    case Ent::E_POINT: common("POINT"); dw(s,10,e.a.x());dw(s,20,e.a.y()); break;
    case Ent::E_TEXT: common("TEXT"); dw(s,10,e.a.x());dw(s,20,e.a.y());dw(s,40,e.h);
        dw(s,1,e.text); if(std::fabs(e.rot)>1e-9)dw(s,50,deg(e.rot)); break;
    case Ent::E_PLINE:{
        common("POLYLINE"); dw(s,66,1); dw(s,70,e.closed?1:0); dw(s,10,0.0);dw(s,20,0.0);
        for(auto& v:e.p){ dw(s,0,"VERTEX"); dw(s,8,e.layer); dw(s,10,v.x()); dw(s,20,v.y()); }
        dw(s,0,"SEQEND"); break; }
    case Ent::E_DIM:{
        DimGeom g=dimGeom(e);
        for(auto&L:g.lines){ Ent x=e; x.type=Ent::E_LINE; x.a=L.first; x.b=L.second; writeOneDxf(s,x); }
        for(auto&ar:g.arrows){
            dw(s,0,"SOLID"); dw(s,8,e.layer); if(e.color!=256)dw(s,62,e.color);
            QPointF p0=ar[0],p1=ar[1],p2=ar[2];
            dw(s,10,p0.x());dw(s,20,p0.y()); dw(s,11,p1.x());dw(s,21,p1.y());
            dw(s,12,p2.x());dw(s,22,p2.y()); dw(s,13,p2.x());dw(s,23,p2.y());
        }
        Ent t=e; t.type=Ent::E_TEXT; t.a=g.textPos; t.rot=g.textAng; t.text=g.text; writeOneDxf(s,t);
        break; }
    }
}
QString Editor::writeEntitiesDxf(const QVector<Ent>& es){
    QString s; for(auto& e:es) writeOneDxf(s,e); return s;
}
QString Editor::writeDxf(){
    QString s;
    dw(s,0,"SECTION"); dw(s,2,"HEADER");
    dw(s,9,"$ACADVER"); dw(s,1,"AC1009");
    QRectF b=docBBox();
    dw(s,9,"$EXTMIN"); dw(s,10,b.left());dw(s,20,b.bottom());dw(s,30,0.0);
    dw(s,9,"$EXTMAX"); dw(s,10,b.right());dw(s,20,b.top());dw(s,30,0.0);
    dw(s,0,"ENDSEC");
    dw(s,0,"SECTION"); dw(s,2,"TABLES");
    dw(s,0,"TABLE"); dw(s,2,"LTYPE"); dw(s,70,4);
    struct LT{const char*n;const char*d;QVector<double>p;double tot;};
    QVector<LT> lts={{"CONTINUOUS","Solid line",{},0},
                     {"DASHED","__ __ __",{0.5,-0.25},0.75},
                     {"CENTER","____ _ ____",{1.25,-0.25,0.25,-0.25},2.0},
                     {"DOTTED",". . .",{0.0,-0.25},0.25}};
    for(auto& lt:lts){ dw(s,0,"LTYPE"); dw(s,2,lt.n); dw(s,70,0); dw(s,3,lt.d);
        dw(s,72,65); dw(s,73,lt.p.size()); dw(s,40,lt.tot);
        for(double d:lt.p) dw(s,49,d); }
    dw(s,0,"ENDTAB");
    dw(s,0,"TABLE"); dw(s,2,"LAYER"); dw(s,70,doc.layers.size());
    for(auto it=doc.layers.begin();it!=doc.layers.end();++it){
        dw(s,0,"LAYER"); dw(s,2,it.key()); dw(s,70,0);
        dw(s,62,it->on?it->color:-it->color); dw(s,6,it->ltype);
    }
    dw(s,0,"ENDTAB"); dw(s,0,"ENDSEC");
    dw(s,0,"SECTION"); dw(s,2,"ENTITIES");
    s+=writeEntitiesDxf(doc.ents);
    dw(s,0,"ENDSEC"); dw(s,0,"EOF");
    return s;
}
bool Editor::readDxf(const QString& content,Doc& out,QString& errstr,int& skipped){
    out=Doc();
    QStringList lines=content.split('\n');
    struct Pair{int code;QString val;};
    QVector<Pair> pairs;
    for(int i=0;i+1<lines.size();i+=2){
        bool ok; int code=lines[i].trimmed().toInt(&ok);
        if(!ok){ // resync: skip one line
            i-=1; continue; }
        QString v=lines[i+1]; v.remove('\r');
        pairs.append(Pair{code,v.trimmed()});
    }
    QString section,table,curType,curLayerName;
    Ent cur; bool have=false;
    Layer curLay; bool inLay=false;
    bool plineActive=false; Ent pl; double lastX=0; bool haveX=false;
    QPointF solidP[4]; int solidN=0;
    auto flush=[&](){
        if(!have) return;
        have=false;
        if(cur.layer.isEmpty()) cur.layer="0";
        if(!out.layers.contains(cur.layer)) out.layers[cur.layer]=Layer();
        bool valid=true;
        if(cur.type==Ent::E_LINE&&vlen(cur.b-cur.a)<1e-12) valid=false;
        if((cur.type==Ent::E_CIRCLE||cur.type==Ent::E_ARC)&&cur.r<=0) valid=false;
        if(cur.type==Ent::E_PLINE&&cur.p.size()<2) valid=false;
        if(valid){ cur.id=out.nextId++; out.ents.append(cur); }
        cur=Ent();
    };
    auto flushPline=[&](){
        if(!plineActive) return; plineActive=false;
        if(pl.p.size()>=2){ if(pl.layer.isEmpty())pl.layer="0";
            if(!out.layers.contains(pl.layer))out.layers[pl.layer]=Layer();
            pl.id=out.nextId++; out.ents.append(pl); }
        pl=Ent();
    };
    auto flushSolid=[&](){
        if(solidN>=3){ Ent e; e.type=Ent::E_PLINE; e.closed=true; e.layer=cur.layer.isEmpty()?"0":cur.layer;
            e.color=cur.color; e.ltype=cur.ltype;
            e.p<<solidP[0]<<solidP[1]<<solidP[3];
            if(vlen(solidP[3]-solidP[2])>1e-9) e.p<<solidP[2];
            if(!out.layers.contains(e.layer))out.layers[e.layer]=Layer();
            e.id=out.nextId++; out.ents.append(e); }
        solidN=0;
    };
    for(const Pair& pr:pairs){
        int c=pr.code; const QString& v=pr.val;
        if(c==0){
            if(curType=="SOLID") flushSolid();
            if(v=="SECTION"){ section=""; continue; }
            if(v=="ENDSEC"){ flush(); flushPline(); section.clear(); table.clear(); continue; }
            if(v=="TABLE"){ table=""; continue; }
            if(v=="ENDTAB"){ if(inLay){ out.layers[curLayerName]=curLay; inLay=false; } table.clear(); continue; }
            if(v=="EOF"){ flush(); flushPline(); break; }
            if(section=="TABLES"&&table=="LAYER"){
                if(v=="LAYER"){ if(inLay)out.layers[curLayerName]=curLay;
                    curLay=Layer(); curLayerName=""; inLay=true; continue; }
            }
            if(section=="ENTITIES"){
                if(v=="VERTEX"){ if(plineActive&&haveX){ pl.p.append(QPointF(lastX,cur.a.y())); }
                    haveX=false; continue; }
                if(v=="SEQEND"){ flushPline(); continue; }
                flush();
                curType=v;
                if(v=="LINE"){ cur.type=Ent::E_LINE; have=true; }
                else if(v=="CIRCLE"){ cur.type=Ent::E_CIRCLE; have=true; }
                else if(v=="ARC"){ cur.type=Ent::E_ARC; have=true; cur.a0=0;cur.a1=PI; }
                else if(v=="POINT"){ cur.type=Ent::E_POINT; have=true; }
                else if(v=="TEXT"){ cur.type=Ent::E_TEXT; have=true; }
                else if(v=="LWPOLYLINE"){ cur.type=Ent::E_PLINE; have=true; haveX=false; }
                else if(v=="POLYLINE"){ plineActive=true; pl=Ent(); pl.type=Ent::E_PLINE; haveX=false; }
                else if(v=="SOLID"){ cur=Ent(); solidN=0; }
                else { if(v!="VERTEX"&&v!="SEQEND") skipped++; }
                continue;
            }
            continue;
        }
        if(c==2){
            if(section.isEmpty()&&pairs.size()>0){ }
            if(table.isEmpty()&&section=="TABLES"){ table=v; continue; }
            if(section.isEmpty()){ section=v; continue; }
            if(inLay){ curLayerName=v; continue; }
            continue;
        }
        if(section=="TABLES"&&inLay){
            if(c==62){ int col=v.toInt(); curLay.on=col>=0; curLay.color=std::abs(col)==0?7:std::abs(col); }
            if(c==6) curLay.ltype=v.toUpper()=="CONTINUOUS"?"CONTINUOUS":v.toUpper();
            continue;
        }
        if(section!="ENTITIES") continue;
        bool ok; double d=v.toDouble(&ok);
        if(curType=="POLYLINE"&&plineActive){
            if(c==8)pl.layer=v; else if(c==62)pl.color=v.toInt();
            else if(c==6)pl.ltype=v.toUpper()=="CONTINUOUS"?"":v.toUpper();
            else if(c==70)pl.closed=(v.toInt()&1)!=0;
            continue;
        }
        if(curType=="VERTEX"){
            if(c==10&&ok){ lastX=d; haveX=true; }
            if(c==20&&ok&&haveX){ pl.p.append(QPointF(lastX,d)); haveX=false; }
            continue;
        }
        if(curType=="SOLID"){
            if(c==8)cur.layer=v; else if(c==62)cur.color=v.toInt(); else if(c==6)cur.ltype=v.toUpper();
            if(c==10&&ok)solidP[0].setX(d); if(c==20&&ok){solidP[0].setY(d);solidN=std::max(solidN,1);}
            if(c==11&&ok)solidP[1].setX(d); if(c==21&&ok){solidP[1].setY(d);solidN=std::max(solidN,2);}
            if(c==12&&ok)solidP[2].setX(d); if(c==22&&ok){solidP[2].setY(d);solidN=std::max(solidN,3);}
            if(c==13&&ok)solidP[3].setX(d); if(c==23&&ok){solidP[3].setY(d);solidN=std::max(solidN,4);}
            continue;
        }
        if(!have) continue;
        switch(c){
        case 8: cur.layer=v; break;
        case 62: cur.color=v.toInt(); if(cur.color==0)cur.color=256; break;
        case 6: cur.ltype=v.toUpper()=="CONTINUOUS"?"":v.toUpper(); break;
        case 10: if(ok){ if(cur.type==Ent::E_LINE)cur.a.setX(d);
            else if(cur.type==Ent::E_CIRCLE||cur.type==Ent::E_ARC)cur.c.setX(d);
            else if(cur.type==Ent::E_PLINE){lastX=d;haveX=true;}
            else cur.a.setX(d); } break;
        case 20: if(ok){ if(cur.type==Ent::E_LINE)cur.a.setY(d);
            else if(cur.type==Ent::E_CIRCLE||cur.type==Ent::E_ARC)cur.c.setY(d);
            else if(cur.type==Ent::E_PLINE){ if(haveX){cur.p.append(QPointF(lastX,d));haveX=false;} }
            else cur.a.setY(d); } break;
        case 11: if(ok)cur.b.setX(d); break;
        case 21: if(ok)cur.b.setY(d); break;
        case 40: if(ok){ if(cur.type==Ent::E_TEXT)cur.h=d; else cur.r=d; } break;
        case 50: if(ok){ if(cur.type==Ent::E_ARC)cur.a0=normAng(rad(d));
            else if(cur.type==Ent::E_TEXT)cur.rot=rad(d); } break;
        case 51: if(ok)cur.a1=normAng(rad(d)); break;
        case 1: cur.text=v; break;
        case 70: if(cur.type==Ent::E_PLINE)cur.closed=(v.toInt()&1)!=0; break;
        default: break;
        }
    }
    flush(); flushPline();
    if(out.layers.isEmpty()) out.layers["0"]=Layer();
    if(out.ents.isEmpty()&&skipped==0){ errstr="no entities found (is this an ASCII DXF?)"; return false; }
    return true;
}
/* ------------------------- render ---------------------------------------- */
QRectF Editor::docBBox(){
    QRectF b; bool first=true;
    for(auto& e:doc.ents){
        if(!doc.layers.value(e.layer).on) continue;
        QRectF eb=e.bbox();
        if(first){b=eb;first=false;} else b=b.united(eb);
    }
    return b;
}
QColor Editor::entColor(const Ent& e){
    int c=e.color==256?doc.layers.value(e.layer).color:e.color;
    return aciColor(c);
}
QPen Editor::entPen(const Ent& e,int mode){
    QColor col=entColor(e);
    if(mode==2) col.setAlpha(150);
    if(mode==3) col=col.lighter(135);
    QPen pen(col); pen.setCosmetic(true);
    pen.setWidthF(mode==3?2.0:1.0);
    QString lt=e.ltype.isEmpty()?doc.layers.value(e.layer).ltype:e.ltype;
    QVector<double> pat=ltypePattern(lt);
    if(mode==1){ pen.setStyle(Qt::DashLine); pen.setDashPattern({4,3}); }
    else if(!pat.isEmpty()) pen.setDashPattern(pat);
    return pen;
}
void Editor::drawEnt(QPainter& p,const Ent& e,int mode){
    p.setPen(entPen(e,mode)); p.setBrush(Qt::NoBrush);
    auto S=[&](QPointF w){ return cv->w2s(w); };
    switch(e.type){
    case Ent::E_LINE: p.drawLine(S(e.a),S(e.b)); break;
    case Ent::E_CIRCLE:{ QPointF c=S(e.c); double r=e.r*cv->scale;
        p.drawEllipse(c,r,r); break; }
    case Ent::E_ARC:{ double rs=e.r*cv->scale;
        double dth = rs>0.3 ? 2*std::acos(qBound(-1.0,1.0-0.15/rs,1.0)) : PI/8;
        dth=qBound(0.002,dth,PI/8);
        int n=qBound(8,(int)std::ceil(sweepOf(e.a0,e.a1)/dth),4096);
        QPolygonF pl; for(auto& w:arcPts(e.c,e.r,e.a0,e.a1,n)) pl<<S(w);
        p.drawPolyline(pl); break; }
    case Ent::E_PLINE:{ QPolygonF pl; for(auto& w:e.p)pl<<S(w);
        if(e.closed&&pl.size()>2)pl<<pl.first(); p.drawPolyline(pl); break; }
    case Ent::E_POINT:{ QPointF c=S(e.a);
        p.drawLine(c+QPointF(-3,0),c+QPointF(3,0)); p.drawLine(c+QPointF(0,-3),c+QPointF(0,3));
        p.drawPoint(c); break; }
    case Ent::E_TEXT:{
        double px=e.h*cv->scale;
        QPointF sp=S(e.a);
        if(px<2.5){ double w=textWidthF(e.text,e.h)*cv->scale;
            QPointF d=QPointF(std::cos(e.rot),-std::sin(e.rot));
            p.drawLine(sp,sp+d*w); break; }
        p.save(); p.translate(sp); p.rotate(-deg(e.rot));
        QFont f("Arial"); f.setPixelSize(qMax(3,(int)std::round(px))); p.setFont(f);
        p.drawText(QPointF(0,0),e.text); p.restore(); break; }
    case Ent::E_DIM:{
        DimGeom g=dimGeom(e);
        for(auto&L:g.lines) p.drawLine(S(L.first),S(L.second));
        p.setBrush(entColor(e));
        for(auto&ar:g.arrows){ QPolygonF sp; for(auto& w:ar)sp<<S(w); p.drawPolygon(sp); }
        p.setBrush(Qt::NoBrush);
        double px=e.h*cv->scale;
        if(px>=2.5){ QPointF sp=S(g.textPos);
            p.save(); p.translate(sp); p.rotate(-deg(g.textAng));
            QFont f("Arial"); f.setPixelSize(qMax(3,(int)std::round(px))); p.setFont(f);
            QFontMetricsF fm(f); double w=fm.horizontalAdvance(g.text);
            p.drawText(QPointF(-w/2,0),g.text); p.restore(); }
        break; }
    }
}
void Editor::drawScene(QPainter& p,QSize sz){
    p.fillRect(QRect(QPoint(0,0),sz),QColor("#0b0e11"));
    // grid
    if(gridOn){
        double sp=gridSp;
        while(sp*cv->scale<8) sp*=2;
        QRectF vr=cv->viewRect();
        double x0=std::floor(vr.left()/sp)*sp, y0=std::floor(vr.bottom()/sp)*sp;
        int nx=(int)((vr.right()-x0)/sp)+2, ny=(int)((vr.top()-y0)/sp)+2;
        if(nx>0&&ny>0&&(qint64)nx*ny<60000){
            QColor minor("#242b33"),major("#39424c");
            for(int i=0;i<nx;++i){ double wx=x0+i*sp;
                long long k=std::llround(wx/gridSp);
                for(int j=0;j<ny;++j){ double wy=y0+j*sp;
                    long long k2=std::llround(wy/gridSp);
                    bool maj=(k%5==0&&k2%5==0);
                    QPointF s=cv->w2s(QPointF(wx,wy));
                    p.setPen(maj?major:minor); p.drawPoint(s);
                } }
            // axes
            p.setPen(QPen(QColor(70,44,48),1));
            QPointF a1=cv->w2s(QPointF(vr.left(),0)),a2=cv->w2s(QPointF(vr.right(),0));
            p.drawLine(a1,a2);
            p.setPen(QPen(QColor(44,66,52),1));
            QPointF b1=cv->w2s(QPointF(0,vr.bottom())),b2=cv->w2s(QPointF(0,vr.top()));
            p.drawLine(b1,b2);
        }
    }
    QRectF vr=cv->viewRect().adjusted(-30/cv->scale,-30/cv->scale,30/cv->scale,30/cv->scale);
    for(auto& e:doc.ents){
        if(!doc.layers.value(e.layer).on) continue;
        // a straight horizontal/vertical line has a zero-height/width box, which intersects() never accepts
        QRectF eb=e.bbox(); const double t=0.5/cv->scale;
        if(!eb.adjusted(-t,-t,t,t).intersects(vr)) continue;
        drawEnt(p,e,sel.contains(e.id)?1:0);
    }
    // grips (idle only)
    if(kind==KIdle&&!sel.isEmpty()){
        for(auto id:sel){
            const Ent* e=doc.find(id); if(!e) continue;
            for(auto& g:e->grips()){
                QPointF s=cv->w2s(g.p);
                p.fillRect(QRectF(s.x()-3.5,s.y()-3.5,7,7),QColor("#3d8bff"));
                p.setPen(QPen(QColor("#0b0e11"),1)); p.drawRect(QRectF(s.x()-3.5,s.y()-3.5,7,7));
            }
        }
    }
}
static void drawSnapMarker(QPainter& p,QPointF s,int type){
    QPen pen(QColor("#ffcf33")); pen.setWidthF(1.6); p.setPen(pen); p.setBrush(Qt::NoBrush);
    const double r=5.5;
    switch(type){
    case OS_END: p.drawRect(QRectF(s.x()-r,s.y()-r,2*r,2*r)); break;
    case OS_MID:{ QPolygonF t; t<<s+QPointF(0,-r-1)<<s+QPointF(r+1,r)<<s+QPointF(-r-1,r); p.drawPolygon(t); break; }
    case OS_CEN: p.drawEllipse(s,r,r); break;
    case OS_QUA:{ QPolygonF d; d<<s+QPointF(0,-r-1)<<s+QPointF(r+1,0)<<s+QPointF(0,r+1)<<s+QPointF(-r-1,0); p.drawPolygon(d); break; }
    case OS_NOD: p.drawEllipse(s,r,r); p.drawLine(s+QPointF(-r,-r),s+QPointF(r,r)); p.drawLine(s+QPointF(-r,r),s+QPointF(r,-r)); break;
    case OS_INT: p.drawLine(s+QPointF(-r,-r),s+QPointF(r,r)); p.drawLine(s+QPointF(-r,r),s+QPointF(r,-r)); break;
    case OS_NEA: p.drawLine(s+QPointF(-r,-r),s+QPointF(r,-r)); p.drawLine(s+QPointF(r,-r),s+QPointF(-r,r));
                 p.drawLine(s+QPointF(-r,r),s+QPointF(r,r)); break;
    case OS_GRID: p.drawLine(s+QPointF(-r,0),s+QPointF(r,0)); p.drawLine(s+QPointF(0,-r),s+QPointF(0,r));
                  p.drawPoint(s); break;
    }
}
void Editor::drawOverlay(QPainter& p){
    if(!cv->inside&&kind!=KPan) { /* still draw UCS icon */ }
    QSize sz=cv->size();
    // UCS icon
    { QPointF o(26,sz.height()-26);
      p.setPen(QPen(QColor("#e05555"),1.6)); p.drawLine(o,o+QPointF(24,0));
      p.drawLine(o+QPointF(24,0),o+QPointF(18,-3)); p.drawLine(o+QPointF(24,0),o+QPointF(18,3));
      p.setPen(QPen(QColor("#55c07a"),1.6)); p.drawLine(o,o+QPointF(0,-24));
      p.drawLine(o+QPointF(0,-24),o+QPointF(-3,-18)); p.drawLine(o+QPointF(0,-24),o+QPointF(3,-18));
      QFont f=p.font(); f.setPointSize(8); f.setBold(true); p.setFont(f);
      p.setPen(QColor("#e05555")); p.drawText(o+QPointF(28,4),"X");
      p.setPen(QColor("#55c07a")); p.drawText(o+QPointF(-4,-29),"Y");
      p.setPen(QColor("#8b949e")); p.drawText(o+QPointF(-14,14),"W"); }
    if(!cv->inside) return;
    QPointF sp=cv->mousePos; QPointF eff=cv->effW;
    auto S=[&](QPointF w){ return cv->w2s(w); };
    bool usePoint=(kind==KPoint||(kind==KNumber&&allowPV)||hotValid);
    // crosshair
    if(kind!=KPan&&!cv->panning){
        p.setPen(QPen(QColor(150,160,172,190),1));
        p.drawLine(QPointF(0,sp.y()),QPointF(sz.width(),sp.y()));
        p.drawLine(QPointF(sp.x(),0),QPointF(sp.x(),sz.height()));
        if(kind==KIdle||kind==KSelect){
            p.setPen(QPen(QColor("#e6edf3"),1));
            p.drawRect(QRectF(sp.x()-4,sp.y()-4,8,8));
        }
    }
    // hover highlight
    if(hoverId&&(kind==KIdle||kind==KSelect||kind==KPickOne||kind==KTrimPick)){
        const Ent* e=doc.find(hoverId);
        if(e) drawEnt(p,*e,3);
    }
    // rubber bands
    p.setRenderHint(QPainter::Antialiasing);
    if(hotValid){
        drawEnt(p,hotPreview,2);
        QPointF g=S(hotPreview.grips().value(hotGrip).p);
        p.fillRect(QRectF(g.x()-4,g.y()-4,8,8),QColor("#ff5555"));
    }
    else if(usePoint&&cmd=="LINE"&&!pts.isEmpty()){
        p.setPen(QPen(QColor("#9ad1ff"),1)); p.drawLine(S(pts.last()),S(eff));
    }
    else if(usePoint&&cmd=="PLINE"&&!pts.isEmpty()){
        QPolygonF pl; for(auto& w:pts)pl<<S(w); pl<<S(eff);
        p.setPen(QPen(QColor("#9ad1ff"),1)); p.drawPolyline(pl);
    }
    else if(usePoint&&cmd=="RECT"&&!pts.isEmpty()){
        p.setPen(QPen(QColor("#9ad1ff"),1));
        p.drawRect(QRectF(S(pts[0]),S(eff)).normalized());
    }
    else if(usePoint&&cmd=="CIRCLE"&&step==1&&pts.size()==1){
        double r=vlen(eff-pts[0])*cv->scale; QPointF c=S(pts[0]);
        p.setPen(QPen(QColor("#9ad1ff"),1)); p.drawEllipse(c,r,r);
        p.drawLine(c,S(eff));
    }
    else if(usePoint&&cmd=="CIRCLE"&&step==2&&pts.size()==1){
        double r=vlen(eff-pts[0])*cv->scale/2; QPointF c=S(pts[0]);
        p.setPen(QPen(QColor("#9ad1ff"),1)); p.drawEllipse(c,r,r);
    }
    else if(usePoint&&cmd=="CIRCLE"&&(step==11||step==12||step==21)&&!pts.isEmpty()){
        QPointF c; double r,a0,a1; QVector<QPointF> pp=pts; pp<<eff;
        if(step==21){ c=(pp[0]+pp[1])/2; r=vlen(pp[1]-pp[0])/2;
            QPointF cs=S(c); p.setPen(QPen(QColor("#9ad1ff"),1)); p.drawEllipse(cs,r*cv->scale,r*cv->scale); }
        else if(pp.size()>=3&&arc3p(pp[0],pp[1],pp[2],c,r,a0,a1)){
            QPolygonF pl; for(auto& w:arcPts(c,r,0,2*PI-1e-6,72))pl<<S(w);
            p.setPen(QPen(QColor("#9ad1ff"),1)); p.drawPolyline(pl); }
    }
    else if(usePoint&&cmd=="ARC"){
        p.setPen(QPen(QColor("#9ad1ff"),1));
        if(step==1) p.drawLine(S(pts[0]),S(eff));
        else if(step==2){ QPointF c; double r,a0,a1;
            if(arc3p(pts[0],pts[1],eff,c,r,a0,a1)){
                QPolygonF pl; for(auto& w:arcPts(c,r,a0,a1,48))pl<<S(w); p.drawPolyline(pl); }
            else { p.drawLine(S(pts[0]),S(pts[1])); p.drawLine(S(pts[1]),S(eff)); } }
        else if(step==31) p.drawLine(S(pts[0]),S(eff));
        else if(step==32){ QPointF c=pts[0]; double r=vlen(pts[1]-c);
            double a0=normAng(std::atan2(pts[1].y()-c.y(),pts[1].x()-c.x()));
            double a1=normAng(std::atan2(eff.y()-c.y(),eff.x()-c.x()));
            QPolygonF pl; for(auto& w:arcPts(c,r,a0,a1,48))pl<<S(w); p.drawPolyline(pl);
            p.drawLine(S(c),S(eff)); }
    }
    else if(usePoint&&(cmd=="MOVE"||cmd=="COPY"||cmd=="ROTATE"||cmd=="SCALE"||cmd=="MIRROR")&&step>=2&&!pts.isEmpty()){
        QPointF base=pts[0];
        if(cmd=="MIRROR"){
            p.setPen(QPen(QColor("#ffd479"),1,Qt::DashLine)); p.drawLine(S(base),S(eff));
            if(vlen(eff-base)>1e-9) for(auto id:sel){ const Ent* e=doc.find(id);
                if(e) drawEnt(p,e->mirrored(base,eff),2); }
        } else {
            for(auto id:sel){ const Ent* e=doc.find(id); if(!e) continue;
                Ent g=*e;
                if(cmd=="MOVE"||cmd=="COPY") g=e->moved(eff-base);
                else if(cmd=="ROTATE") g=e->rotated(base,std::atan2(eff.y()-base.y(),eff.x()-base.x()));
                else if(cmd=="SCALE"){ double f=vlen(eff-base); if(f>1e-9)g=e->scaled(base,f); }
                drawEnt(p,g,2); }
            p.setPen(QPen(QColor("#ffd479"),1,Qt::DashLine)); p.drawLine(S(base),S(eff));
        }
    }
    else if(usePoint&&cmd=="OFFSET"&&step==2&&pickId1){
        const Ent* e=doc.find(pickId1);
        if(e){ Ent out; if(offsetEnt(*e,offsetD,eff,out)) drawEnt(p,out,2); }
    }
    else if(usePoint&&(cmd=="DIMLINEAR"||cmd=="DIMALIGNED")&&step==2&&pts.size()==2){
        Ent e; e.type=Ent::E_DIM; e.layer=doc.curLayer; e.color=curColor; e.h=2.5*dimScale;
        e.a=pts[0]; e.b=pts[1]; e.c=eff;
        if(cmd=="DIMALIGNED")e.dimStyle=2;
        else if(dimOv>=0)e.dimStyle=dimOv;
        else { QPointF mid=(pts[0]+pts[1])/2;
            e.dimStyle=std::fabs(eff.y()-mid.y())>=std::fabs(eff.x()-mid.x())?0:1; }
        drawEnt(p,e,2);
    }
    else if(usePoint&&cmd=="AREA"&&!pts.isEmpty()){
        QPolygonF pl; for(auto& w:pts)pl<<S(w); pl<<S(eff);
        p.setPen(QPen(QColor("#9ad1ff"),1)); p.drawPolyline(pl);
        p.setPen(QPen(QColor("#9ad1ff"),1,Qt::DashLine)); p.drawLine(S(eff),S(pts[0]));
    }
    else if(usePoint&&cmd=="ZOOM"&&step==1&&!pts.isEmpty()){
        p.setPen(QPen(QColor("#ffd479"),1));
        p.drawRect(QRectF(S(pts[0]),S(eff)).normalized());
    }
    // trim/extend hover preview
    if(kind==KTrimPick&&hoverId&&edgeIds.size()<=500){
        const Ent* t=doc.find(hoverId);
        if(t){
            QVector<const Ent*> edges;
            for(auto eid:edgeIds){ const Ent* e=doc.find(eid); if(e)edges.append(e); }
            bool ext=(cmd=="EXTEND")!=(QGuiApplication::keyboardModifiers()&Qt::ShiftModifier);
            TrimResult R=computeTrim(*t,edges,cv->cursorW,ext);
            if(R.ok){
                if(ext&&R.added.size()==2){ p.setPen(QPen(QColor("#55e07a"),2,Qt::DashLine));
                    p.drawLine(S(R.added[0]),S(R.added[1])); }
                else if(R.removed.size()>=2){ QPolygonF pl; for(auto& w:R.removed)pl<<S(w);
                    p.setPen(QPen(QColor("#ff5f56"),2,Qt::DashLine)); p.drawPolyline(pl); }
            }
        }
    }
    // selection window
    if(cv->dragSel&&cv->dragMoved){
        QRectF r(QPointF(cv->dragStart),sp); r=r.normalized();
        bool crossing=sp.x()<cv->dragStart.x();
        if(crossing){ p.setPen(QPen(QColor("#37c978"),1,Qt::DashLine)); p.setBrush(QColor(55,201,120,26)); }
        else { p.setPen(QPen(QColor("#3b82f6"),1)); p.setBrush(QColor(59,130,246,26)); }
        p.drawRect(r);
    }
    // snap marker
    if(cv->snap.valid&&usePoint){
        QPointF ms=S(cv->snap.p);
        drawSnapMarker(p,ms,cv->snap.type);
        QFont f=p.font(); f.setPointSize(8); p.setFont(f);
        QRectF tr(ms.x()+10,ms.y()-24,QFontMetrics(f).horizontalAdvance(cv->snap.label)+10,16);
        p.setPen(QPen(QColor("#2f3a44"),1)); p.setBrush(QColor(16,20,25,225));
        p.drawRoundedRect(tr,3,3);
        p.setPen(QColor("#ffcf33")); p.drawText(tr.adjusted(5,0,0,0),Qt::AlignVCenter,cv->snap.label);
    }
    // dynamic readout
    if(usePoint){
        QString txt; QPointF base;
        if(basePoint(base)){
            QPointF d=eff-base;
            txt=fmt(vlen(d))+" < "+fmt2(deg(normAng(std::atan2(d.y(),d.x()))))+"°";
            if(cmd=="AREA"&&pts.size()>=2){
                double a=0; QVector<QPointF> pp=pts; pp<<eff; int n=pp.size();
                for(int i=0;i<n;++i){QPointF x=pp[i],y=pp[(i+1)%n];a+=x.x()*y.y()-y.x()*x.y();}
                txt+="   A="+fmt(std::fabs(a)/2);
            }
        } else txt=fmtPt(eff);
        QFont f=p.font(); f.setPointSize(9); p.setFont(f);
        QFontMetrics fm(f);
        QRectF tr(sp.x()+16,sp.y()+14,fm.horizontalAdvance(txt)+12,18);
        if(tr.right()>sz.width()-4) tr.moveRight(sp.x()-16);
        if(tr.bottom()>sz.height()-4) tr.moveBottom(sp.y()-14);
        p.setPen(QPen(QColor("#2f3a44"),1)); p.setBrush(QColor(16,20,25,225));
        p.drawRoundedRect(tr,3,3);
        p.setPen(QColor("#cfe3f5")); p.drawText(tr.adjusted(6,0,0,0),Qt::AlignVCenter,txt);
    }
}
/* ------------------------- sync ui --------------------------------------- */
void Editor::syncUi(){
    if(!mw) return;
    QString name=doc.path.isEmpty()?QString("Drawing%1.dxf").arg(mw->newCount):QFileInfo(doc.path).fileName();
    mw->setWindowTitle("MiniCAD R14 — ["+name+"]"+(doc.modified?" *":""));
    mw->rebuildLayerCombo(); mw->rebuildViewCombo();
    { QSignalBlocker b(mw->colorCombo);
      int i=mw->colorCombo->findData(curColor); if(i>=0)mw->colorCombo->setCurrentIndex(i); }
    { QSignalBlocker b(mw->ltypeCombo);
      int i=mw->ltypeCombo->findData(curLtype); if(i>=0)mw->ltypeCombo->setCurrentIndex(i); }
    for(auto pr:{std::make_pair(mw->tSnap,snapOn),std::make_pair(mw->tGrid,gridOn),
                 std::make_pair(mw->tOrtho,orthoOn),std::make_pair(mw->tOsnap,osnapOn)}){
        QSignalBlocker b(pr.first); pr.first->setChecked(pr.second);
    }
    mw->countLbl->setText(QString::number(doc.ents.size())+" objects");
    mw->aUndo->setEnabled(!undoStack.isEmpty());
    mw->aRedo->setEnabled(!redoStack.isEmpty());
    if(scriptRunning){ mw->scriptLbl->setText(QString("SCRIPT %1/%2 — Esc stops").arg(scriptDone).arg(scriptTotal));
        mw->scriptLbl->show(); }
    else mw->scriptLbl->hide();
}
/* ==========================================================================
   CANVAS events
   ========================================================================== */
void Canvas::zoomExtents(bool animate,double margin){
    if(!ed) return;
    QRectF b=ed->docBBox();
    QPointF c; double s;
    if(b.isNull()||b.width()<1e-9&&b.height()<1e-9){
        c=b.isNull()?QPointF(0,0):b.center(); s=std::min(width(),height())/240.0;
    } else {
        c=b.center();
        double sw=width()/std::max(1e-9,b.width()), sh=height()/std::max(1e-9,b.height());
        s=std::min(sw,sh)/margin;
        if(b.width()<1e-9) s=sh/margin; if(b.height()<1e-9) s=sw/margin;
    }
    if(animate) animateTo(c,s); else setView(c,s);
}
void Canvas::zoomWindow(QPointF a,QPointF b){
    QRectF r=QRectF(a,b).normalized();
    QPointF sa=w2s(r.topLeft()),sb=w2s(r.bottomRight());
    if(std::fabs(sa.x()-sb.x())<3||std::fabs(sa.y()-sb.y())<3){
        zoomAt(2,w2s(r.center())); return;
    }
    double s=std::min(width()/std::max(1e-9,r.width()),height()/std::max(1e-9,r.height()));
    animateTo(r.center(),s);
}
void Canvas::paintEvent(QPaintEvent*){
    QPainter p(this);
    if(!ed){ p.fillRect(rect(),QColor("#0b0e11")); return; }
    if(!cacheValid||cache.size()!=size()*devicePixelRatioF()){
        qreal dpr=devicePixelRatioF();
        cache=QPixmap(size()*dpr); cache.setDevicePixelRatio(dpr);
        QPainter cp(&cache); cp.setRenderHint(QPainter::Antialiasing);
        ed->drawScene(cp,size()); cp.end();
        cacheValid=true;
    }
    p.drawPixmap(0,0,cache);
    p.setRenderHint(QPainter::Antialiasing);
    ed->drawOverlay(p);
}
void Canvas::mousePressEvent(QMouseEvent* ev){
    if(!ed) return;
    setFocus(); stopAnim();
    if(ed->scriptRunning) return;
    mousePos=ev->pos(); inside=true;
    if(ev->button()==Qt::MiddleButton){
        if(midClock.isValid()&&midClock.elapsed()<400){ pushPrev(); zoomExtents(); midClock.invalidate(); return; }
        midClock.restart();
        panning=true; panStart=ev->pos(); panCenter0=center;
        setCursor(Qt::ClosedHandCursor);
        pushPrev();
        return;
    }
    if(ev->button()==Qt::RightButton){
        if(ed->hotValid){ ed->clearHot(); update(); return; }
        if(ed->kind==KIdle){
            if(!ed->sel.isEmpty()){
                QMenu m(this);
                m.addAction(makeIcon("erase"),"Erase",this,[this](){ ed->runCommand("ERASE"); });
                m.addAction(makeIcon("move"),"Move",this,[this](){ ed->runCommand("MOVE"); });
                m.addAction(makeIcon("copy"),"Copy",this,[this](){ ed->runCommand("COPY"); });
                m.addAction(makeIcon("rotate"),"Rotate",this,[this](){ ed->runCommand("ROTATE"); });
                m.addAction(makeIcon("scale"),"Scale",this,[this](){ ed->runCommand("SCALE"); });
                m.addAction(makeIcon("mirror"),"Mirror",this,[this](){ ed->runCommand("MIRROR"); });
                m.addSeparator();
                m.addAction("Copy to clipboard",this,[this](){ ed->runCommand("COPYCLIP"); });
                m.addAction("Properties (CHPROP)",this,[this](){ ed->runCommand("CHPROP"); });
                m.addSeparator();
                m.addAction("Clear selection",this,[this](){ ed->sel.clear(); invalidate(); });
                m.exec(ev->globalPos());
            } else ed->repeatLast();
        }
        else { ed->con->answer(""); ed->feedEnter(); }
        return;
    }
    if(ev->button()!=Qt::LeftButton) return;
    bool shift=ev->modifiers()&Qt::ShiftModifier;
    QPointF eff=ed->effective(ev->pos());
    if(ed->hotValid){ ed->commitGrip(eff); return; }
    switch(ed->kind){
    case KPan:
        panning=true; panStart=ev->pos(); panCenter0=center;
        setCursor(Qt::ClosedHandCursor); pushPrev(); return;
    case KIdle:
        if(ed->gripAt(ev->pos())) return;
        pressPick=ed->hitTest(ev->pos()); pressShift=shift;
        dragSel=true; dragMoved=false; dragStart=ev->pos();
        return;
    case KSelect:
        pressPick=ed->hitTest(ev->pos()); pressShift=shift;
        dragSel=true; dragMoved=false; dragStart=ev->pos();
        return;
    case KPoint:
        ed->con->answer(fmtPt(eff)); ed->feedPoint(eff); update(); return;
    case KNumber:
        if(ed->allowPV){ ed->con->answer(fmtPt(eff)); ed->pointAsValue(eff); update(); }
        return;
    case KPickOne: case KTrimPick:{
        quint64 id=ed->hitTest(ev->pos());
        if(id){ ed->con->answer(fmtPt(cursorW)); ed->feedPick(id,cursorW,shift); update(); }
        return; }
    default: return;
    }
}
void Canvas::mouseMoveEvent(QMouseEvent* ev){
    if(!ed) return;
    mousePos=ev->pos(); inside=true;
    if(panning){
        QPoint d=ev->pos()-panStart;
        center=QPointF(panCenter0.x()-d.x()/scale,panCenter0.y()+d.y()/scale);
        invalidate();
        ed->mw->setCoords(fmtPt(s2w(ev->pos())));
        return;
    }
    if(dragSel&&(ev->pos()-dragStart).manhattanLength()>4) dragMoved=true;
    ed->effective(ev->pos());
    ed->updateHover(ev->pos());
    if(ed->hotValid){
        int i=ed->doc.idx(ed->hotEnt);
        if(i>=0){ ed->hotPreview=ed->doc.ents[i]; ed->hotPreview.applyGrip(ed->hotGrip,effW); }
    }
    QPointF base;
    if((ed->kind==KPoint||ed->hotValid)&&ed->basePoint(base)){
        QPointF d=effW-base;
        ed->mw->setCoords(fmt(vlen(d))+" < "+fmt2(deg(normAng(std::atan2(d.y(),d.x()))))+"°");
    } else ed->mw->setCoords(fmtPt(cursorW));
    update();
}
void Canvas::mouseReleaseEvent(QMouseEvent* ev){
    if(!ed) return;
    if(ev->button()==Qt::MiddleButton||(ev->button()==Qt::LeftButton&&panning)){
        panning=false;
        setCursor(ed->kind==KPan?Qt::OpenHandCursor:Qt::BlankCursor);
        return;
    }
    if(ev->button()!=Qt::LeftButton) return;
    if(ed->hotValid&&dragMoved){ ed->commitGrip(ed->effective(ev->pos())); return; }
    if(!dragSel) return;
    dragSel=false;
    QPointF w1=s2w(dragStart),w2=s2w(ev->pos());
    if(dragMoved){
        bool crossing=ev->pos().x()<dragStart.x();
        if(ed->kind==KSelect){ ed->windowSel(w1,w2,crossing,true); ed->reask(); }
        else if(ed->kind==KIdle){ ed->windowSel(w1,w2,crossing,pressShift); }
    } else {
        if(ed->kind==KSelect){
            if(pressPick) ed->pickAtScreen(ev->pos(),ev->modifiers()&Qt::ShiftModifier);
            ed->reask();
        } else if(ed->kind==KIdle){
            ed->pickAtScreen(ev->pos(),ev->modifiers()&Qt::ShiftModifier);
        }
    }
    dragMoved=false;
    update();
}
void Canvas::mouseDoubleClickEvent(QMouseEvent* ev){
    if(!ed) return;
    if(ev->button()==Qt::MiddleButton){ pushPrev(); zoomExtents(); return; }
    if(ev->button()==Qt::LeftButton&&ed->kind==KIdle){
        quint64 id=ed->hitTest(ev->pos());
        if(id){ ed->sel.clear(); ed->sel.insert(id); ed->runCommand("CHPROP"); }
    }
}
void Canvas::wheelEvent(QWheelEvent* ev){
    if(!ed) return;
    stopAnim();
    int dy=ev->angleDelta().y(); if(dy==0) return;
    if(!wheelClock.isValid()||wheelClock.elapsed()>500) pushPrev();
    wheelClock.restart();
    zoomAt(std::pow(1.25,dy>0?1:-1),wheelPos(ev));
    ed->effective(wheelPos(ev));
}
void Canvas::enterEvent(QEvent*){ inside=true; update(); }
void Canvas::leaveEvent(QEvent*){ inside=false; if(ed){ed->hoverId=0; ed->mw->setCoords(" "); invalidate();} update(); }
void Canvas::resizeEvent(QResizeEvent*){ invalidate(); }
void Canvas::keyPressEvent(QKeyEvent* ev){
    if(!ed) return;
    if(ev->key()==Qt::Key_Escape){
        if(ed->hotValid){ ed->clearHot(); update(); return; }
        ed->cancel(); return;
    }
    if(ev->key()==Qt::Key_Return||ev->key()==Qt::Key_Enter||ev->key()==Qt::Key_Space){
        if(ed->kind!=KIdle) ed->con->answer("");
        ed->feedEnter(); return;
    }
    if(ev->key()==Qt::Key_Delete){
        if(!ed->sel.isEmpty()){
            ed->echoCmd("ERASE"); ed->pushUndo();
            int n=ed->eraseIds(ed->sel);
            ed->echo(QString::number(n)+" erased","val");
            ed->sel.clear(); ed->finish();
        }
        return;
    }
    if(ev->matches(QKeySequence::SelectAll)){ ed->selectAll(); return; }
    if(ev->key()==Qt::Key_C&&(ev->modifiers()&Qt::ControlModifier)&&(ev->modifiers()&Qt::ShiftModifier)){
        ed->runCommand("COPYCLIP"); return;
    }
    if(ev->key()==Qt::Key_V&&(ev->modifiers()&Qt::ControlModifier)){ ed->runCommand("PASTECLIP"); return; }
    if(!ev->text().isEmpty()||ev->key()==Qt::Key_Backspace||ev->key()==Qt::Key_Tab
       ||ev->key()==Qt::Key_Up||ev->key()==Qt::Key_Down){
        ed->con->in->setFocus();
        QApplication::sendEvent(ed->con->in,ev);
        return;
    }
    QWidget::keyPressEvent(ev);
}
/* ------------------------- console input keys ---------------------------- */
void LineIn::keyPressEvent(QKeyEvent* e){
    Editor* ed=con->ed;
    if(e->key()==Qt::Key_Escape){ clear(); ed->cancel(); return; }
    if(e->key()==Qt::Key_Space&&ed->kind!=KString){
        QString t=text(); clear();
        con->history.removeAll(t); if(!t.isEmpty())con->history.prepend(t);
        con->histIdx=-1;
        ed->submit(t); return;
    }
    if(e->key()==Qt::Key_Up){
        if(con->history.isEmpty()) return;
        if(con->histIdx==-1) con->draft=text();
        con->histIdx=qMin(con->histIdx+1,con->history.size()-1);
        setText(con->history[con->histIdx]); return;
    }
    if(e->key()==Qt::Key_Down){
        if(con->histIdx<=0){ con->histIdx=-1; setText(con->draft); return; }
        con->histIdx--; setText(con->history[con->histIdx]); return;
    }
    if(e->key()==Qt::Key_Tab){
        QString t=text().trimmed();
        QStringList cand;
        if(ed->kind==KIdle){
            static QStringList all={"LINE","CIRCLE","ARC","PLINE","RECT","POINT","TEXT","DIMLINEAR","DIMALIGNED",
                "ERASE","MOVE","COPY","ROTATE","SCALE","MIRROR","OFFSET","TRIM","EXTEND","CHAMFER","FILLET",
                "EXPLODE","CHPROP","SELECT","DIST","AREA","LIST","ID","STATUS","GRID","SNAP","ORTHO","OSNAP",
                "LAYER","COLOR","LINETYPE","DIMSCALE","PICKSTYLE","ZOOM","PAN","VIEW","REGEN","SCRIPT","OPEN",
                "SAVE","SAVEAS","QSAVE","NEW","UNDO","REDO","GROUP","UNGROUP","COPYCLIP","PASTECLIP",
                "PNGOUT","SVGOUT","HELP","QUIT"};
            for(auto& c:all) if(c.startsWith(t.toUpper())) cand<<c;
        } else {
            for(auto& o:ed->opts) if(o.startsWith(t,Qt::CaseInsensitive)) cand<<o;
            if(ed->kind==KSelect) for(auto& k:{"ALL","P","R","A","U"})
                if(QString(k).startsWith(t.toUpper())) cand<<k;
        }
        if(cand.size()==1) setText(cand[0]);
        else if(cand.size()>1){
            QString pref=cand[0];
            for(auto& c:cand){ int i=0; while(i<pref.size()&&i<c.size()&&pref[i].toUpper()==c[i].toUpper())++i; pref=pref.left(i); }
            setText(pref);
            ed->echo(cand.join("  "),"dim");
        }
        return;
    }
    QLineEdit::keyPressEvent(e);
}
/* ==========================================================================
   MAIN WINDOW build
   ========================================================================== */
static QToolButton* mkToggle(const QString& t,QStatusBar* sb){
    QToolButton* b=new QToolButton; b->setText(t); b->setCheckable(true);
    b->setFocusPolicy(Qt::NoFocus); b->setCursor(Qt::PointingHandCursor);
    sb->addPermanentWidget(b); return b;
}
void MainWindow::buildStatus(){
    coordsLbl=new QLabel(" "); coordsLbl->setFont(con->mono);
    coordsLbl->setMinimumWidth(280);
    statusBar()->addWidget(coordsLbl);
    scriptLbl=new QLabel; scriptLbl->setStyleSheet("color:#b45309;font-weight:bold;padding:0 8px;");
    statusBar()->addPermanentWidget(scriptLbl); scriptLbl->hide();
    countLbl=new QLabel("0 objects"); countLbl->setStyleSheet("color:#5b6570;padding:0 8px;");
    statusBar()->addPermanentWidget(countLbl);
    tSnap=mkToggle("SNAP",statusBar()); tGrid=mkToggle("GRID",statusBar());
    tOrtho=mkToggle("ORTHO",statusBar()); tOsnap=mkToggle("OSNAP",statusBar());
    tSnap->setToolTip("Snap to grid spacing (F9)"); tGrid->setToolTip("Grid display (F7)");
    tOrtho->setToolTip("Orthogonal constraint (F8)"); tOsnap->setToolTip("Running object snaps (F3)");
    connect(tSnap,&QToolButton::toggled,this,[this](bool on){ ed->snapOn=on;
        ed->echo("Snap "+QString(on?"ON":"OFF"),"val"); ed->cv->invalidate(); ed->syncUi(); });
    connect(tGrid,&QToolButton::toggled,this,[this](bool on){ ed->gridOn=on;
        ed->echo("Grid "+QString(on?"ON":"OFF"),"val"); ed->cv->invalidate(); ed->syncUi(); });
    connect(tOrtho,&QToolButton::toggled,this,[this](bool on){ ed->orthoOn=on;
        ed->echo("Ortho "+QString(on?"ON":"OFF"),"val"); ed->syncUi(); });
    connect(tOsnap,&QToolButton::toggled,this,[this](bool on){ ed->osnapOn=on;
        ed->echo("Osnap "+QString(on?"ON":"OFF"),"val"); ed->syncUi(); });
    statusBar()->setStyleSheet("QStatusBar{background:#eceef1;}"
        "QStatusBar QToolButton{padding:2px 10px;font-size:11px;font-weight:bold;color:#6b7480;"
        "border:1px solid #d4d8de;border-radius:3px;margin:1px 2px;background:#f6f7f9;}"
        "QStatusBar QToolButton:checked{background:#dbe8ff;color:#1d4ed8;border-color:#8fb3f5;}"
        "QStatusBar QToolButton:hover{border-color:#9aa4b0;}");
}
void MainWindow::buildToolbars(){
    QToolBar* std=addToolBar("Standard"); std->setIconSize(QSize(18,18));
    auto act=[&](QToolBar* tb,const QString& icon,const QString& tip,std::function<void()> fn)->QAction*{
        QAction* a=tb->addAction(makeIcon(icon),""); a->setToolTip(tip);
        connect(a,&QAction::triggered,this,[fn](){ fn(); }); return a;
    };
    act(std,"new","New drawing (Ctrl+N)",[this](){ ed->runCommand("NEW"); });
    act(std,"open","Open DXF (Ctrl+O)",[this](){ ed->runCommand("OPEN"); });
    act(std,"save","Save (Ctrl+S)",[this](){ ed->runCommand("QSAVE"); });
    std->addSeparator();
    aUndo=act(std,"undo","Undo (Ctrl+Z)",[this](){ ed->pushUndo(); ed->undo(1); ed->syncUi(); });
    aRedo=act(std,"redo","Redo (Ctrl+Y)",[this](){ ed->redo(); ed->syncUi(); });
    std->addSeparator();
    act(std,"pan","Pan — interactive (P)",[this](){ ed->runCommand("PAN"); });
    act(std,"zoomwin","Zoom Window (Z)",[this](){ ed->runCommand("ZOOM"); });
    act(std,"zoomprev","Zoom Previous",[this](){ ed->cv->pushPrev(); ed->cv->zoomPrev(); });
    act(std,"zoomext","Zoom Extents",[this](){ ed->cv->pushPrev(); ed->cv->zoomExtents(); });
    std->addSeparator();
    act(std,"script","Run script (.scr)",[this](){ ed->runCommand("SCRIPT"); });
    act(std,"png","Export PNG of current view",[this](){ ed->runCommand("PNGOUT"); });
    std->addSeparator();
    viewCombo=new QComboBox; viewCombo->setMinimumWidth(120); viewCombo->setToolTip("Named views (VIEW)");
    std->addWidget(viewCombo);
    connect(viewCombo,QOverload<int>::of(&QComboBox::activated),this,[this](int i){
        if(i>0){ QString n=viewCombo->itemText(i);
            if(ed->doc.views.contains(n)){ ed->cv->pushPrev(); View v=ed->doc.views[n];
                ed->cv->animateTo(v.c,v.s); ed->echo("View "+n+" restored.","ok"); } }
        cv->setFocus(); });
    act(std,"view","Save current view (VIEW S)",[this](){ ed->runCommand("VIEW","S"); });
    std->addSeparator();
    act(std,"help","Command reference (F1)",[this](){ showHelpDialog(this); });
    addToolBarBreak();
    QToolBar* props=addToolBar("Object Properties"); props->setIconSize(QSize(16,16));
    act(props,"layer","Layer manager (LA)",[this](){ showLayerDialog(ed,this); });
    layerCombo=new QComboBox; layerCombo->setMinimumWidth(150); layerCombo->setToolTip("Current layer");
    props->addWidget(layerCombo);
    connect(layerCombo,QOverload<int>::of(&QComboBox::activated),this,[this](int i){
        QString n=layerCombo->itemText(i).remove(" (off)");
        ed->setLayerCurrent(n); ed->echo("Current layer: "+n,"val"); cv->setFocus(); });
    colorCombo=new QComboBox; colorCombo->setMinimumWidth(110); colorCombo->setToolTip("Current color (COL)");
    { QList<int> cols={256,1,2,3,4,5,6,7,8,9,30};
      for(int c:cols){ QPixmap pm(14,14); pm.fill(Qt::transparent); QPainter p(&pm);
          if(c==256){ p.setPen(QColor("#555")); p.drawLine(2,12,12,2); p.drawRect(1,1,12,12); }
          else { p.fillRect(2,2,10,10,aciColor(c)); p.setPen(QColor("#555")); p.drawRect(1,1,12,12); }
          p.end(); colorCombo->addItem(QIcon(pm),aciName(c),c); } }
    props->addWidget(colorCombo);
    connect(colorCombo,QOverload<int>::of(&QComboBox::activated),this,[this](int i){
        ed->curColor=colorCombo->itemData(i).toInt();
        ed->echo("Current color: "+ed->colorName(ed->curColor),"val"); cv->setFocus(); });
    ltypeCombo=new QComboBox; ltypeCombo->setMinimumWidth(120); ltypeCombo->setToolTip("Current linetype (LT)");
    { QStringList names={"ByLayer","Continuous","Dashed","Center","Dotted"};
      QStringList data={"","CONTINUOUS","DASHED","CENTER","DOTTED"};
      for(int i=0;i<names.size();++i){ QPixmap pm(30,12); pm.fill(Qt::transparent); QPainter p(&pm);
          QPen pen(QColor("#39424e")); pen.setWidth(2);
          QVector<double> pat=ltypePattern(data[i]); if(!pat.isEmpty())pen.setDashPattern(pat);
          p.setPen(pen); p.drawLine(2,6,28,6); p.end();
          ltypeCombo->addItem(QIcon(pm),names[i],data[i]=="CONTINUOUS"?"":data[i]); } }
    props->addWidget(ltypeCombo);
    connect(ltypeCombo,QOverload<int>::of(&QComboBox::activated),this,[this](int i){
        ed->curLtype=ltypeCombo->itemData(i).toString();
        ed->echo("Current linetype: "+(ed->curLtype.isEmpty()?"BYLAYER":ed->curLtype),"val"); cv->setFocus(); });
    props->addSeparator();
    act(props,"group","Group objects (G)",[this](){ ed->runCommand("GROUP"); });
    act(props,"ungroup","Ungroup (UNG)",[this](){ ed->runCommand("UNGROUP"); });
    props->addSeparator();
    act(props,"osnap","Drafting / object snap settings (OS)",[this](){ showDraftingDialog(ed,this,1); });
    QToolBar* draw=new QToolBar("Draw",this); draw->setObjectName("Draw"); addToolBar(Qt::LeftToolBarArea,draw);
    draw->setIconSize(QSize(18,18));
    struct B{const char*i;const char*cmd;const char*tip;};
    QVector<B> db={{"line","LINE","Line (L)"},{"pline","PLINE","Polyline (PL)"},
        {"circle","CIRCLE","Circle (C) — 3P / 2P / Diameter"},{"arc","ARC","Arc (A) — 3-point or Center"},
        {"rect","RECT","Rectangle (REC)"},{"point","POINT","Point (PO)"},
        {"text","TEXT","Single-line text (T)"},{"dimlin","DIMLINEAR","Linear dimension (DLI)"},
        {"dimali","DIMALIGNED","Aligned dimension (DAL)"}};
    for(auto& b:db) act(draw,b.i,b.tip,[this,b](){ ed->runCommand(b.cmd); });
    QToolBar* mod=new QToolBar("Modify",this); mod->setObjectName("Modify"); addToolBar(Qt::LeftToolBarArea,mod);
    mod->setIconSize(QSize(18,18));
    QVector<B> mb={{"erase","ERASE","Erase (E)"},{"move","MOVE","Move (M)"},{"copy","COPY","Copy — multiple (CO)"},
        {"rotate","ROTATE","Rotate (RO)"},{"mirror","MIRROR","Mirror (MI)"},{"scale","SCALE","Scale (SC)"},
        {"trim","TRIM","Trim (TR) — Shift = extend"},{"extend","EXTEND","Extend (EX)"},
        {"chamfer","CHAMFER","Chamfer (CHA) — Distance / Polyline"},{"fillet","FILLET","Fillet (F) — Radius / Polyline"},
        {"offset","OFFSET","Offset (O)"},{"explode","EXPLODE","Explode (X)"}};
    for(auto& b:mb) act(mod,b.i,b.tip,[this,b](){ ed->runCommand(b.cmd); });
    for(QToolBar* tb:{std,props,draw,mod}){
        tb->setStyleSheet("QToolBar{spacing:2px;padding:2px;background:#f3f4f6;border:none;}"
                          "QToolButton{padding:3px;border-radius:3px;}"
                          "QToolButton:hover{background:#e2e8f0;}QToolButton:pressed{background:#cbd5e1;}");
        for(QWidget* w:tb->findChildren<QWidget*>())
            if(!qobject_cast<QComboBox*>(w)) w->setFocusPolicy(Qt::NoFocus);
    }
}
void MainWindow::buildMenus(){
    auto add=[&](QMenu* m,const QString& icon,const QString& text,const QString& sc,std::function<void()> fn)->QAction*{
        QAction* a=m->addAction(icon.isEmpty()?QIcon():makeIcon(icon),text);
        if(!sc.isEmpty())a->setShortcut(QKeySequence(sc));
        connect(a,&QAction::triggered,this,[fn](){ fn(); }); return a;
    };
    QMenu* file=menuBar()->addMenu("&File");
    add(file,"new","&New","Ctrl+N",[this](){ ed->runCommand("NEW"); });
    add(file,"open","&Open DXF…","Ctrl+O",[this](){ ed->runCommand("OPEN"); });
    add(file,"save","&Save","Ctrl+S",[this](){ ed->runCommand("QSAVE"); });
    add(file,"","Save &As…","Ctrl+Shift+S",[this](){ ed->runCommand("SAVEAS"); });
    file->addSeparator();
    add(file,"script","Run &Script…","",[this](){ ed->runCommand("SCRIPT"); });
    file->addSeparator();
    add(file,"png","Export &PNG…","",[this](){ ed->runCommand("PNGOUT"); });
    add(file,"svg","Export S&VG…","",[this](){ ed->runCommand("SVGOUT"); });
    file->addSeparator();
    add(file,"","E&xit","",[this](){ ed->runCommand("QUIT"); });
    QMenu* edit=menuBar()->addMenu("&Edit");
    add(edit,"undo","&Undo","Ctrl+Z",[this](){ ed->pushUndo(); ed->undo(1); ed->syncUi(); });
    add(edit,"redo","&Redo","Ctrl+Y",[this](){ ed->redo(); ed->syncUi(); });
    edit->addSeparator();
    add(edit,"copy","Copy to &clipboard","Ctrl+Shift+C",[this](){ ed->runCommand("COPYCLIP"); });
    add(edit,"","&Paste clipboard","Ctrl+V",[this](){ ed->runCommand("PASTECLIP"); });
    edit->addSeparator();
    add(edit,"erase","&Erase","",[this](){ ed->runCommand("ERASE"); });
    add(edit,"","Select &All","",[this](){ ed->selectAll(); });
    edit->addSeparator();
    add(edit,"group","&Group…","",[this](){ ed->runCommand("GROUP"); });
    add(edit,"ungroup","&Ungroup…","",[this](){ ed->runCommand("UNGROUP"); });
    add(edit,"","&Properties (CHPROP)","",[this](){ ed->runCommand("CHPROP"); });
    QMenu* view=menuBar()->addMenu("&View");
    add(view,"zoomext","Zoom &Extents","",[this](){ ed->cv->pushPrev(); ed->cv->zoomExtents(); });
    add(view,"zoomwin","Zoom &Window","",[this](){ ed->runCommand("ZOOM"); });
    add(view,"zoomprev","Zoom &Previous","",[this](){ ed->cv->pushPrev(); ed->cv->zoomPrev(); });
    add(view,"","Zoom &In","",[this](){ ed->cv->pushPrev(); ed->cv->zoomAt(2,QPointF(cv->width()/2.0,cv->height()/2.0)); });
    add(view,"","Zoom &Out","",[this](){ ed->cv->pushPrev(); ed->cv->zoomAt(0.5,QPointF(cv->width()/2.0,cv->height()/2.0)); });
    add(view,"pan","&Pan (interactive)","",[this](){ ed->runCommand("PAN"); });
    view->addSeparator();
    add(view,"view","&Save named view…","",[this](){ ed->runCommand("VIEW","S"); });
    add(view,"","&Restore named view…","",[this](){ ed->runCommand("VIEW","R"); });
    view->addSeparator();
    add(view,"regen","&Regenerate","",[this](){ ed->runCommand("REGEN"); });
    add(view,"","&Text window","F2",[this](){ showHistoryDialog(this); });
    QMenu* drawM=menuBar()->addMenu("&Draw");
    for(auto pr:{std::make_pair("line","LINE"),std::make_pair("pline","PLINE"),std::make_pair("circle","CIRCLE"),
                 std::make_pair("arc","ARC"),std::make_pair("rect","RECT"),std::make_pair("point","POINT"),
                 std::make_pair("text","TEXT"),std::make_pair("dimlin","DIMLINEAR"),std::make_pair("dimali","DIMALIGNED")}){
        QString c=pr.second;
        add(drawM,pr.first,c,"",[this,c](){ ed->runCommand(c); });
    }
    QMenu* modM=menuBar()->addMenu("&Modify");
    for(auto pr:{std::make_pair("erase","ERASE"),std::make_pair("move","MOVE"),std::make_pair("copy","COPY"),
                 std::make_pair("rotate","ROTATE"),std::make_pair("mirror","MIRROR"),std::make_pair("scale","SCALE"),
                 std::make_pair("trim","TRIM"),std::make_pair("extend","EXTEND"),std::make_pair("chamfer","CHAMFER"),
                 std::make_pair("fillet","FILLET"),std::make_pair("offset","OFFSET"),std::make_pair("explode","EXPLODE")}){
        QString c=pr.second;
        add(modM,pr.first,c,"",[this,c](){ ed->runCommand(c); });
    }
    QMenu* tools=menuBar()->addMenu("&Tools");
    add(tools,"osnap","&Drafting Settings…","",[this](){ showDraftingDialog(ed,this,0); });
    add(tools,"layer","&Layer Manager…","",[this](){ showLayerDialog(ed,this); });
    tools->addSeparator();
    QMenu* inq=tools->addMenu("&Inquiry");
    add(inq,"dist","&Distance","",[this](){ ed->runCommand("DIST"); });
    add(inq,"area","&Area","",[this](){ ed->runCommand("AREA"); });
    add(inq,"list","&List","",[this](){ ed->runCommand("LIST"); });
    add(inq,"","&ID point","",[this](){ ed->runCommand("ID"); });
    add(inq,"status","&Status","",[this](){ ed->runCommand("STATUS"); });
    QMenu* help=menuBar()->addMenu("&Help");
    add(help,"help","&Command Reference","F1",[this](){ showHelpDialog(this); });
    add(help,"","&About MiniCAD R14","",[this](){ showHelpDialog(this); });
    menuBar()->setStyleSheet("QMenuBar{background:#f3f4f6;}QMenuBar::item:selected{background:#dbe8ff;}");
}
void MainWindow::buildShortcuts(){
    auto sc=[&](const QString& key,std::function<void()> fn){
        QShortcut* s=new QShortcut(QKeySequence(key),this);
        connect(s,&QShortcut::activated,this,[fn](){ fn(); });
    };
    sc("F2",[this](){ showHistoryDialog(this); });
    sc("F3",[this](){ ed->osnapOn=!ed->osnapOn; ed->echo("Osnap "+QString(ed->osnapOn?"ON":"OFF"),"val"); ed->syncUi(); });
    sc("F7",[this](){ ed->gridOn=!ed->gridOn; ed->echo("Grid "+QString(ed->gridOn?"ON":"OFF"),"val"); ed->cv->invalidate(); ed->syncUi(); });
    sc("F8",[this](){ ed->orthoOn=!ed->orthoOn; ed->echo("Ortho "+QString(ed->orthoOn?"ON":"OFF"),"val"); ed->syncUi(); });
    sc("F9",[this](){ ed->snapOn=!ed->snapOn; ed->echo("Snap "+QString(ed->snapOn?"ON":"OFF"),"val"); ed->syncUi(); });
}
/* ==========================================================================
   ICONS
   ========================================================================== */
QIcon makeIcon(const QString& n){
    QPixmap pm(36,36); pm.setDevicePixelRatio(2); pm.fill(Qt::transparent);
    QPainter p(&pm); p.setRenderHint(QPainter::Antialiasing);   // DPR 2: drawn in 18x18 logical units
    QColor ink("#39424e"),geo("#0b7285"),mod("#b45309"),vw("#4d7c0f");
    QPen pen(ink); pen.setWidthF(1.5); pen.setCapStyle(Qt::RoundCap); p.setPen(pen);
    auto P=[&](QColor c){ QPen q(c); q.setWidthF(1.5); q.setCapStyle(Qt::RoundCap); p.setPen(q); };
    if(n=="app"){ p.setBrush(QColor("#0b0e11")); p.setPen(Qt::NoPen); p.drawRoundedRect(QRectF(1,1,16,16),3,3);
        P(QColor("#6fc3ff")); p.drawLine(9,3,9,15); p.drawLine(3,9,15,9);
        P(QColor("#ffcf33")); p.drawRect(QRectF(6.5,6.5,5,5)); }
    else if(n=="new"){ p.drawRect(QRectF(4,2,10,14)); p.drawLine(11,2,14,5); p.drawLine(14,5,14,16); }
    else if(n=="open"){ P(mod); p.drawRect(QRectF(2,6,14,9)); p.drawLine(2,6,5,3); p.drawLine(5,3,9,3); p.drawLine(9,3,10,6); }
    else if(n=="save"){ P(geo); p.drawRect(QRectF(2,2,14,14)); p.drawRect(QRectF(5,2,8,5)); p.drawRect(QRectF(4,9,10,7)); }
    else if(n=="script"){ p.drawRect(QRectF(3,2,11,14)); p.drawLine(5,5,11,5); p.drawLine(5,8,11,8); p.drawLine(5,11,9,11);
        P(mod); p.drawLine(11,12,16,12); p.drawLine(14,10,16,12); p.drawLine(14,14,16,12); }
    else if(n=="png"||n=="svg"){ p.drawRect(QRectF(2,3,14,12)); P(geo);
        p.drawLine(3,13,7,8); p.drawLine(7,8,10,11); p.drawLine(10,11,13,7); p.drawEllipse(QPointF(12,6),1.6,1.6); }
    else if(n=="undo"||n=="redo"){ P(geo); if(n=="redo"){p.translate(18,0);p.scale(-1,1);}
        p.drawArc(QRectF(3,4,12,12),30*16,200*16);
        p.drawLine(4,6,4,11); p.drawLine(4,6,9,6); }
    else if(n=="pan"){ p.drawLine(9,2,9,16); p.drawLine(2,9,16,9);
        p.drawLine(9,2,7,4); p.drawLine(9,2,11,4); p.drawLine(9,16,7,14); p.drawLine(9,16,11,14);
        p.drawLine(2,9,4,7); p.drawLine(2,9,4,11); p.drawLine(16,9,14,7); p.drawLine(16,9,14,11); }
    else if(n=="zoomwin"){ p.drawEllipse(QPointF(7.5,7.5),5.0,5.0); p.drawLine(11,11,16,16);
        P(vw); p.drawRect(QRectF(5,5,5,5)); }
    else if(n=="zoomprev"){ p.drawEllipse(QPointF(7.5,7.5),5.0,5.0); p.drawLine(11,11,16,16);
        P(vw); p.drawLine(5,7.5,10,7.5); p.drawLine(5,7.5,7,5.5); p.drawLine(5,7.5,7,9.5); }
    else if(n=="zoomext"){ P(vw); p.drawRect(QRectF(2,2,14,14));
        p.drawLine(5,9,9,9); p.drawLine(13,9,9,9); p.drawLine(9,5,9,13); }
    else if(n=="line"){ P(geo); p.drawLine(3,15,15,3); p.setBrush(geo);
        p.drawEllipse(QPointF(3,15),1.6,1.6); p.drawEllipse(QPointF(15,3),1.6,1.6); }
    else if(n=="pline"){ P(geo); QPolygonF pl; pl<<QPointF(2,14)<<QPointF(6,5)<<QPointF(11,12)<<QPointF(16,3);
        p.drawPolyline(pl); p.setBrush(geo); for(auto&v:pl)p.drawEllipse(v,1.3,1.3); }
    else if(n=="circle"){ P(geo); p.drawEllipse(QPointF(9,9),6.5,6.5); p.drawPoint(QPointF(9,9)); }
    else if(n=="arc"){ P(geo); p.drawArc(QRectF(2,2,14,14),20*16,140*16); p.drawPoint(QPointF(9,9)); }
    else if(n=="rect"){ P(geo); p.drawRect(QRectF(3,4,12,10)); }
    else if(n=="point"){ P(geo); p.drawLine(6,9,12,9); p.drawLine(9,6,9,12); p.setBrush(geo); p.drawEllipse(QPointF(9,9),1.6,1.6); }
    else if(n=="text"){ QFont f("Arial"); f.setPixelSize(13); f.setBold(true); p.setFont(f); P(geo); p.drawText(QRectF(0,0,18,18),Qt::AlignCenter,"A"); }
    else if(n=="dimlin"){ P(geo); p.drawLine(3,12,15,12); p.drawLine(3,10,3,15); p.drawLine(15,10,15,15);
        p.drawLine(3,12,6,10.5); p.drawLine(3,12,6,13.5); p.drawLine(15,12,12,10.5); p.drawLine(15,12,12,13.5);
        p.drawLine(5,5,5,9); p.drawLine(13,5,13,9); }
    else if(n=="dimali"){ P(geo); p.save(); p.translate(9,9); p.rotate(-30);
        p.drawLine(-6,3,6,3); p.drawLine(-6,1,-6,5); p.drawLine(6,1,6,5); p.restore(); }
    else if(n=="erase"){ P(mod); p.drawLine(4,4,14,14); p.drawLine(14,4,4,14); }
    else if(n=="move"){ P(mod); p.drawLine(9,3,9,15); p.drawLine(3,9,15,9);
        p.drawLine(9,3,7,5); p.drawLine(9,3,11,5); p.drawLine(15,9,13,7); p.drawLine(15,9,13,11); }
    else if(n=="copy"){ P(mod); p.drawRect(QRectF(2,6,8,8)); p.drawRect(QRectF(7,2,8,8)); }
    else if(n=="rotate"){ P(mod); p.drawArc(QRectF(3,3,12,12),40*16,250*16);
        p.drawLine(13,4,15,7); p.drawLine(13,4,10,5); }
    else if(n=="mirror"){ P(mod); QPen d(mod); d.setStyle(Qt::DashLine); d.setWidthF(1.3); p.setPen(d);
        p.drawLine(9,2,9,16); P(mod);
        QPolygonF t1; t1<<QPointF(3,5)<<QPointF(7,9)<<QPointF(3,13); p.drawPolygon(t1);
        QPolygonF t2; t2<<QPointF(15,5)<<QPointF(11,9)<<QPointF(15,13); p.drawPolyline(t2); }
    else if(n=="scale"){ P(mod); p.drawRect(QRectF(2,8,6,6)); p.drawRect(QRectF(6,2,10,10)); }
    else if(n=="trim"){ P(mod); p.drawLine(2,9,16,9); p.drawLine(10,2,10,16);
        QPen d(QColor("#ff5f56")); d.setStyle(Qt::DashLine); d.setWidthF(1.6); p.setPen(d); p.drawLine(10,9,16,9); }
    else if(n=="extend"){ P(mod); p.drawLine(2,9,9,9); p.drawLine(12,2,12,16);
        QPen d(QColor("#37c978")); d.setStyle(Qt::DashLine); d.setWidthF(1.6); p.setPen(d); p.drawLine(9,9,12,9); }
    else if(n=="chamfer"){ P(mod); p.drawLine(3,3,3,15); p.drawLine(3,15,15,15);
        P(geo); p.drawLine(3,9,9,15); }
    else if(n=="fillet"){ P(mod); p.drawLine(3,3,3,9); p.drawLine(9,15,15,15);
        P(geo); p.drawArc(QRectF(3,9,12,12),90*16,90*16); }
    else if(n=="offset"){ P(mod); p.drawArc(QRectF(1,1,16,16),0,180*16);
        P(geo); p.drawArc(QRectF(5,5,8,8),0,180*16); }
    else if(n=="explode"){ P(mod); p.drawRect(QRectF(6,6,6,6));
        p.drawLine(2,2,5,5); p.drawLine(16,2,13,5); p.drawLine(2,16,5,13); p.drawLine(16,16,13,13); }
    else if(n=="layer"){ P(geo); QPolygonF d1; d1<<QPointF(9,2)<<QPointF(16,6)<<QPointF(9,10)<<QPointF(2,6);
        p.drawPolygon(d1); p.drawPolyline(QPolygonF()<<QPointF(2,10)<<QPointF(9,14)<<QPointF(16,10));
        p.drawPolyline(QPolygonF()<<QPointF(2,13)<<QPointF(9,17)<<QPointF(16,13)); }
    else if(n=="group"){ P(mod); p.drawRect(QRectF(2,2,7,7)); p.drawRect(QRectF(9,9,7,7));
        p.drawLine(9,6,12,6); p.drawLine(12,6,12,9); }
    else if(n=="ungroup"){ P(mod); p.drawRect(QRectF(2,2,7,7)); p.drawRect(QRectF(9,9,7,7));
        P(QColor("#ff5f56")); p.drawLine(10,4,15,8); p.drawLine(15,4,10,8); }
    else if(n=="osnap"){ P(geo); p.drawEllipse(QPointF(9,9),6.0,6.0);
        p.drawLine(9,1,9,5); p.drawLine(9,13,9,17); p.drawLine(1,9,5,9); p.drawLine(13,9,17,9);
        P(QColor("#e0a020")); p.drawRect(QRectF(6.5,6.5,5,5)); }
    else if(n=="view"){ P(vw); p.drawRect(QRectF(2,4,14,11)); p.drawLine(5,7,13,7); p.drawLine(5,10,10,10);
        p.drawLine(9,2,9,4); }
    else if(n=="dist"){ P(vw); p.drawLine(3,14,15,4); p.drawLine(3,14,5,12); p.drawLine(3,14,6,14.5);
        p.drawLine(15,4,13,6); p.drawLine(15,4,12,3.5); }
    else if(n=="area"){ P(vw); QPolygonF pl; pl<<QPointF(3,13)<<QPointF(5,4)<<QPointF(13,5)<<QPointF(15,12);
        p.setBrush(QColor(77,124,15,60)); p.drawPolygon(pl); }
    else if(n=="list"){ p.drawLine(4,4,14,4); p.drawLine(4,8,14,8); p.drawLine(4,12,11,12);
        P(vw); p.drawPoint(QPointF(2,4)); p.drawPoint(QPointF(2,8)); p.drawPoint(QPointF(2,12)); }
    else if(n=="status"){ p.drawRect(QRectF(2,2,14,14)); P(vw);
        p.drawLine(4,6,14,6); p.drawLine(4,9,14,9); p.drawLine(4,12,10,12); }
    else if(n=="regen"){ P(vw); p.drawArc(QRectF(3,3,12,12),0,270*16);
        p.drawLine(15,9,13,6); p.drawLine(15,9,17,6); }
    else if(n=="help"){ QFont f("Arial"); f.setPixelSize(13); f.setBold(true); p.setFont(f);
        P(geo); p.drawText(QRectF(0,0,18,18),Qt::AlignCenter,"?"); }
    else { QFont f("Arial"); f.setPixelSize(10); p.setFont(f);
        p.drawText(QRectF(0,0,18,18),Qt::AlignCenter,n.left(2).toUpper()); }
    p.end();
    return QIcon(pm);
}
/* ==========================================================================
   DIALOGS
   ========================================================================== */
void showLayerDialog(Editor* ed,MainWindow* mw){
    if(!mw->layerDlg){
        QDialog* d=new QDialog(mw); d->setWindowTitle("Layer Manager"); d->resize(430,380);
        QListWidget* list=new QListWidget;
        QLineEdit* name=new QLineEdit; name->setPlaceholderText("new layer name");
        QPushButton* add=new QPushButton("New"); QPushButton* del=new QPushButton("Delete");
        QPushButton* cur=new QPushButton("Set Current");
        QComboBox* col=new QComboBox; for(int c:{1,2,3,4,5,6,7,8,9,30}){
            QPixmap pm(12,12); pm.fill(Qt::transparent); QPainter p(&pm);
            p.fillRect(1,1,10,10,aciColor(c)); p.end(); col->addItem(QIcon(pm),aciName(c),c); }
        QComboBox* lt=new QComboBox; lt->addItems(ltypeNames());
        QCheckBox* on=new QCheckBox("Layer ON (visible)");
        QPushButton* close=new QPushButton("Close");
        QFormLayout* form=new QFormLayout;
        form->addRow("Color:",col); form->addRow("Linetype:",lt); form->addRow(on);
        QHBoxLayout* row=new QHBoxLayout; row->addWidget(name,1); row->addWidget(add);
        QHBoxLayout* btns=new QHBoxLayout; btns->addWidget(cur); btns->addWidget(del); btns->addStretch(); btns->addWidget(close);
        QVBoxLayout* v=new QVBoxLayout(d);
        v->addWidget(list,1); v->addLayout(row); v->addLayout(form); v->addLayout(btns);
        auto refresh=[ed,d,list,col,lt,on](){
            list->blockSignals(true); list->clear();
            QString selName=d->property("selLayer").toString();
            for(auto it=ed->doc.layers.begin();it!=ed->doc.layers.end();++it){
                QListWidgetItem* item=new QListWidgetItem(it.key()+
                    (it.key()==ed->doc.curLayer?"   (current)":"")+(it->on?"":"   [off]"));
                item->setData(Qt::UserRole,it.key());
                QPixmap pm(12,12); pm.fill(Qt::transparent); QPainter p(&pm);
                p.fillRect(1,1,10,10,aciColor(it->color)); p.end();
                item->setIcon(QIcon(pm));
                if(it.key()==ed->doc.curLayer){ QFont f=item->font(); f.setBold(true); item->setFont(f); }
                list->addItem(item);
                if(it.key()==selName) list->setCurrentItem(item);
            }
            if(!list->currentItem()&&list->count())list->setCurrentRow(0);
            list->blockSignals(false);
            QString n=list->currentItem()?list->currentItem()->data(Qt::UserRole).toString():ed->doc.curLayer;
            d->setProperty("selLayer",n);
            Layer L=ed->doc.layers.value(n);
            col->blockSignals(true); int i=col->findData(L.color); if(i>=0)col->setCurrentIndex(i); col->blockSignals(false);
            lt->blockSignals(true); lt->setCurrentText(L.ltype); lt->blockSignals(false);
            on->blockSignals(true); on->setChecked(L.on); on->blockSignals(false);
        };
        d->setProperty("refresh",QVariant::fromValue<std::function<void()>>(refresh));
        QObject::connect(list,&QListWidget::itemSelectionChanged,d,[ed,d,list,refresh](){
            if(list->currentItem()){ d->setProperty("selLayer",list->currentItem()->data(Qt::UserRole).toString()); refresh(); }});
        QObject::connect(list,&QListWidget::itemDoubleClicked,d,[ed,refresh](QListWidgetItem* it){
            ed->setLayerCurrent(it->data(Qt::UserRole).toString()); ed->mutate();
            refresh(); });
        QObject::connect(add,&QPushButton::clicked,d,[ed,name,d,refresh](){
            QString n=name->text().trimmed();
            if(n.isEmpty()||n.contains(QRegExp("[<>/\\\\\":;?*|,=`]"))){ ed->err("Invalid layer name."); return; }
            if(ed->doc.layers.contains(n)){ ed->err("Layer exists."); return; }
            ed->pushUndo(); ed->doc.layers[n]=Layer(); ed->mutate(); name->clear();
            d->setProperty("selLayer",n); refresh(); });
        QObject::connect(del,&QPushButton::clicked,d,[ed,d,refresh](){
            QString n=d->property("selLayer").toString();
            if(n=="0"||n==ed->doc.curLayer){ ed->err("Cannot delete layer 0 or the current layer."); return; }
            ed->pushUndo();
            for(auto& e:ed->doc.ents) if(e.layer==n)e.layer="0";
            ed->doc.layers.remove(n); ed->mutate(); refresh(); });
        QObject::connect(cur,&QPushButton::clicked,d,[ed,d,refresh](){
            ed->setLayerCurrent(d->property("selLayer").toString()); ed->mutate(); refresh(); });
        QObject::connect(col,QOverload<int>::of(&QComboBox::activated),d,[ed,d,col,refresh](int i){
            QString n=d->property("selLayer").toString();
            ed->pushUndo(); ed->doc.layers[n].color=col->itemData(i).toInt(); ed->mutate(); refresh(); });
        QObject::connect(lt,QOverload<int>::of(&QComboBox::activated),d,[ed,d,lt,refresh](int i){
            QString n=d->property("selLayer").toString();
            ed->pushUndo(); ed->doc.layers[n].ltype=lt->itemText(i); ed->mutate(); refresh(); });
        QObject::connect(on,&QCheckBox::toggled,d,[ed,d,refresh](bool v){
            QString n=d->property("selLayer").toString();
            ed->pushUndo(); ed->doc.layers[n].on=v; ed->mutate(); refresh(); });
        QObject::connect(close,&QPushButton::clicked,d,&QDialog::hide);
        mw->layerDlg=d;
    }
    auto rf=mw->layerDlg->property("refresh").value<std::function<void()>>();
    if(rf)rf();
    mw->layerDlg->show(); mw->layerDlg->raise(); mw->layerDlg->activateWindow();
}
void showDraftingDialog(Editor* ed,MainWindow* mw,int tab){
    if(!mw->draftDlg){
        QDialog* d=new QDialog(mw); d->setWindowTitle("Drafting Settings"); d->resize(400,330);
        QTabWidget* tabs=new QTabWidget;
        QWidget* t1=new QWidget; QFormLayout* f1=new QFormLayout(t1);
        QCheckBox* gOn=new QCheckBox("Grid ON (F7)"); QDoubleSpinBox* gSp=new QDoubleSpinBox;
        gSp->setRange(0.0001,1e6); gSp->setDecimals(4);
        QCheckBox* sOn=new QCheckBox("Snap ON (F9)"); QDoubleSpinBox* sSp=new QDoubleSpinBox;
        sSp->setRange(0.0001,1e6); sSp->setDecimals(4);
        QCheckBox* oOn=new QCheckBox("Ortho (F8)");
        f1->addRow(gOn); f1->addRow("Grid spacing:",gSp);
        f1->addRow(sOn); f1->addRow("Snap spacing:",sSp); f1->addRow(oOn);
        QWidget* t2=new QWidget; QVBoxLayout* v2=new QVBoxLayout(t2);
        QCheckBox* master=new QCheckBox("Object Snap ON (F3)");
        QCheckBox* boxes[OS_COUNT];
        QGridLayout* grid=new QGridLayout;
        for(int i=0;i<OS_COUNT;++i){ boxes[i]=new QCheckBox(osNames[i]); grid->addWidget(boxes[i],i/2,i%2); }
        QPushButton* all=new QPushButton("Select All"); QPushButton* clr=new QPushButton("Clear All");
        QHBoxLayout* hb=new QHBoxLayout; hb->addWidget(all); hb->addWidget(clr); hb->addStretch();
        v2->addWidget(master); v2->addLayout(grid); v2->addLayout(hb); v2->addStretch();
        tabs->addTab(t1,"Grid && Snap"); tabs->addTab(t2,"Object Snap");
        QPushButton* close=new QPushButton("Close");
        QVBoxLayout* v=new QVBoxLayout(d); v->addWidget(tabs,1);
        QHBoxLayout* cb=new QHBoxLayout; cb->addStretch(); cb->addWidget(close); v->addLayout(cb);
        auto refresh=[ed,d,gOn,gSp,sOn,sSp,oOn,master,boxes](){
            QSignalBlocker b1(gOn),b2(gSp),b3(sOn),b4(sSp),b5(oOn),b6(master);
            gOn->setChecked(ed->gridOn); gSp->setValue(ed->gridSp);
            sOn->setChecked(ed->snapOn); sSp->setValue(ed->snapSp);
            oOn->setChecked(ed->orthoOn); master->setChecked(ed->osnapOn);
            for(int i=0;i<OS_COUNT;++i){ QSignalBlocker b(boxes[i]); boxes[i]->setChecked(ed->osMode[i]); }
        };
        d->setProperty("refresh",QVariant::fromValue<std::function<void()>>(refresh));
        d->setProperty("tabs",QVariant::fromValue((QObject*)tabs));
        QObject::connect(gOn,&QCheckBox::toggled,d,[ed](bool v){ ed->gridOn=v; ed->cv->invalidate(); ed->syncUi(); });
        QObject::connect(sOn,&QCheckBox::toggled,d,[ed](bool v){ ed->snapOn=v; ed->syncUi(); });
        QObject::connect(oOn,&QCheckBox::toggled,d,[ed](bool v){ ed->orthoOn=v; ed->syncUi(); });
        QObject::connect(gSp,QOverload<double>::of(&QDoubleSpinBox::valueChanged),d,[ed](double v){ ed->gridSp=v; ed->cv->invalidate(); });
        QObject::connect(sSp,QOverload<double>::of(&QDoubleSpinBox::valueChanged),d,[ed](double v){ ed->snapSp=v; });
        QObject::connect(master,&QCheckBox::toggled,d,[ed](bool v){ ed->osnapOn=v; ed->syncUi(); });
        for(int i=0;i<OS_COUNT;++i)
            QObject::connect(boxes[i],&QCheckBox::toggled,d,[ed,i](bool v){ ed->osMode[i]=v; });
        QObject::connect(all,&QPushButton::clicked,d,[ed,refresh](){ for(int i=0;i<OS_COUNT;++i)ed->osMode[i]=true;
            ed->osnapOn=true; ed->syncUi();
            refresh(); });
        QObject::connect(clr,&QPushButton::clicked,d,[ed,refresh](){ for(int i=0;i<OS_COUNT;++i)ed->osMode[i]=false; ed->syncUi();
            refresh(); });
        QObject::connect(close,&QPushButton::clicked,d,&QDialog::hide);
        mw->draftDlg=d;
    }
    auto rf=mw->draftDlg->property("refresh").value<std::function<void()>>(); if(rf)rf();
    auto tabs=mw->draftDlg->property("tabs").value<QObject*>();
    if(auto tw=qobject_cast<QTabWidget*>(tabs)) tw->setCurrentIndex(tab);
    mw->draftDlg->show(); mw->draftDlg->raise(); mw->draftDlg->activateWindow();
}
void showHistoryDialog(MainWindow* mw){
    if(!mw->histDlg){
        QDialog* d=new QDialog(mw); d->setWindowTitle("MiniCAD Text Window (F2)"); d->resize(720,440);
        QTextEdit* v=new QTextEdit(d); v->setReadOnly(true); v->setLineWrapMode(QTextEdit::NoWrap);
        v->setFont(mw->con->mono); v->setDocument(mw->con->hist->document());
        v->setStyleSheet(mw->con->hist->styleSheet());
        QVBoxLayout* l=new QVBoxLayout(d); l->setContentsMargins(0,0,0,0); l->addWidget(v);
        mw->histDlg=d;
    }
    mw->histDlg->show(); mw->histDlg->raise(); mw->histDlg->activateWindow();
}
void showHelpDialog(MainWindow* mw){
    if(!mw->helpDlg){
        QDialog* d=new QDialog(mw); d->setWindowTitle("MiniCAD R14 — Command Reference"); d->resize(680,560);
        QTextBrowser* b=new QTextBrowser(d);
        b->setStyleSheet("QTextBrowser{background:#fbfcfd;font-size:13px;padding:8px;}"
            "QScrollBar:vertical{background:#eceef1;width:10px;}"
            "QScrollBar::handle:vertical{background:#c3c9d1;border-radius:5px;min-height:24px;}"
            "QScrollBar::handle:vertical:hover{background:#a9b2bd;}"
            "QScrollBar::add-line:vertical,QScrollBar::sub-line:vertical{height:0;}");
        b->setHtml(R"HTML(
<h2 style='color:#0b7285'>MiniCAD R14</h2>
<p>A miniature AutoCAD R14-style 2D drafter in one Qt 5.12 C++ file.
The command line is the heart of the program — <b>Enter</b> repeats the last command,
<b>Space</b> acts as Enter, <b>Esc</b> cancels, <b>right-click</b> = Enter / repeat / context menu,
<b>Tab</b> completes commands and options, <b>↑/↓</b> recall history, <b>F2</b> opens the text window.</p>
<h3>Point entry</h3>
<p><code>x,y</code> absolute · <code>@dx,dy</code> relative · <code>@dist&lt;angle</code> polar ·
type a plain <b>distance</b> while pointing the cursor for direct-distance entry.
Options in <code>[Brackets]</code> are typed by their capitals (e.g. <code>D</code> for Distance).
<code>'ZOOM E</code> (apostrophe) zooms transparently inside another command.</p>
<h3>Draw</h3>
<table cellpadding='3'>
<tr><td><b>LINE (L)</b></td><td>chained segments — Undo / Close options</td></tr>
<tr><td><b>CIRCLE (C)</b></td><td>center+radius — Diameter / 2P / 3P</td></tr>
<tr><td><b>ARC (A)</b></td><td>3-point — Center,start,end / Angle</td></tr>
<tr><td><b>PLINE (PL)</b> · <b>RECT (REC)</b></td><td>polylines (Close/Undo) · rectangle</td></tr>
<tr><td><b>POINT (PO)</b> · <b>TEXT (T)</b></td><td>node · single-line text (height, rotation)</td></tr>
<tr><td><b>DIMLINEAR (DLI)</b> · <b>DIMALIGNED (DAL)</b></td><td>dimensions — H/V/Aligned options, DIMSCALE</td></tr>
</table>
<h3>Modify</h3>
<table cellpadding='3'>
<tr><td><b>ERASE (E)</b> <b>MOVE (M)</b> <b>COPY (CO)</b></td><td>copy repeats until Enter</td></tr>
<tr><td><b>ROTATE (RO)</b> <b>SCALE (SC)</b> <b>MIRROR (MI)</b></td><td>base point + angle / factor / mirror line</td></tr>
<tr><td><b>TRIM (TR)</b> / <b>EXTEND (EX)</b></td><td>pick edges (Enter = all), then click the part to remove.
<b>Shift-click flips</b> trim↔extend. Hover shows a red/green preview. Undo option restores the session.</td></tr>
<tr><td><b>CHAMFER (CHA)</b></td><td>Distance sets d1,d2 (0 = corner). Polyline option chamfers every corner.</td></tr>
<tr><td><b>FILLET (F)</b></td><td>Radius (0 = corner). Polyline option fillets every corner (arc approximated).</td></tr>
<tr><td><b>OFFSET (O)</b> <b>EXPLODE (X)</b> <b>CHPROP</b></td><td>parallel copies · break into parts · change Color/Layer/LType</td></tr>
</table>
<h3>Selection &amp; grips</h3>
<p>Click to add, <b>Shift-click</b> removes, drag <b>left→right</b> = window (blue),
<b>right→left</b> = crossing (green). Keywords: <code>ALL P R A U</code>.
Preselected objects are used by the next modify command. With objects selected at rest,
blue <b>grips</b> appear — click one and stretch (endpoints, centers, radii, vertices).
Groups: <b>GROUP</b> name + selection, <b>UNGROUP</b>, PICKSTYLE toggles group picking.</p>
<h3>View &amp; drafting</h3>
<p><b>ZOOM (Z)</b>: window clicks, All/Center/Extents/Previous/In/Out/Scale (nX). Wheel zooms at the cursor,
middle-drag pans, middle double-click = extents. <b>PAN (P)</b> interactive. <b>VIEW (V)</b> Save/Restore/Delete named views.
<b>GRID (F7)</b>, <b>SNAP (F9)</b>, <b>ORTHO (F8)</b>, <b>OSNAP (F3)</b> — running snaps:
Endpoint, Midpoint, Center, Quadrant, Node, Intersection, Nearest, Grid (yellow markers).</p>
<h3>Files, scripts, undo</h3>
<p><b>OPEN / SAVE / SAVEAS / QSAVE / NEW</b> — ASCII <b>DXF R12</b> (layers, colors, linetypes, lines, circles,
arcs, polylines, points, text; dimensions saved exploded). <b>PNGOUT / SVGOUT</b> export the current view.
<b>UNDO (U)</b> n / <b>REDO</b> — full document snapshots. <b>SCRIPT (SCR)</b> runs a .scr file;
each line is one console input, blank line = Enter, <code>;</code> comments, <code>DELAY ms</code> pauses.
Mouse picks can be scripted as coordinates at the current zoom. <b>Esc</b> stops a script.</p>
<pre style='background:#101418;color:#d5dbe3;padding:8px'>; demo.scr
GRID 10
LINE 0,0 120,0 120,80 0,80 C
CIRCLE 60,40 20
LINE 60,10 60,70
TRIM
80,40

60,55

CHAMFER
D
8
8
CHAMFER
110,0
120,10
ZOOM
E</pre>
<h3>Inquiry &amp; misc</h3>
<p><b>DIST (DI)</b> · <b>AREA (AA)</b> (pick polygon points, Enter totals) · <b>LIST (LI)</b> ·
<b>ID</b> · <b>STATUS</b> · <b>LAYER (LA)</b> manager · <b>COLOR</b> · <b>LINETYPE</b> ·
<b>COPYCLIP / PASTECLIP</b> (Ctrl+Shift+C / Ctrl+V on the canvas) · <b>REGEN (RE)</b>.</p>
<p style='color:#6b7480'>Notes: groups &amp; named views are session-only; polyline fillets use a fine
polyline approximation of the arc; DXF dimensions are written as lines/solids/text for interop.
MiniCAD R14 — single file, no moc, Qt 5.12 widgets only.</p>
)HTML");
        QVBoxLayout* l=new QVBoxLayout(d); l->addWidget(b);
        mw->helpDlg=d;
    }
    mw->helpDlg->show(); mw->helpDlg->raise(); mw->helpDlg->activateWindow();
}
/* ==========================================================================
   DEMO + MAIN
   ========================================================================== */
static void seedDemo(Editor* ed){
    Doc& d=ed->doc;
    Layer lc; lc.color=4; lc.ltype="CENTER"; d.layers["CENTER"]=lc;
    Layer ld; ld.color=3; d.layers["DIM"]=ld;
    Layer lt; lt.color=2; d.layers["TEXT"]=lt;
    Layer lh; lh.color=6; d.layers["HOLES"]=lh;
    Layer lp; lp.color=7; d.layers["PART"]=lp;
    auto mk=[&](Ent e,const QString& layer){ e.layer=layer; d.ents.append(e); e.id=d.nextId++;
        d.ents.last().id=e.id; return e.id; };
    auto line=[&](QPointF a,QPointF b,const QString& layer,int color=256,const QString& lt2=""){
        Ent e; e.type=Ent::E_LINE; e.a=a; e.b=b; e.color=color; e.ltype=lt2; return mk(e,layer); };
    auto circ=[&](QPointF c,double r,const QString& layer){
        Ent e; e.type=Ent::E_CIRCLE; e.c=c; e.r=r; return mk(e,layer); };
    Ent plate; plate.type=Ent::E_PLINE; plate.closed=true;
    plate.p<<QPointF(0,0)<<QPointF(160,0)<<QPointF(160,100)<<QPointF(0,100);
    mk(plate,"PART");
    QVector<quint64> holes;
    QVector<QPointF> hc={QPointF(20,20),QPointF(140,20),QPointF(20,80),QPointF(140,80)};
    for(auto& h:hc){
        holes.append(circ(h,8,"HOLES"));
        line(h-QPointF(13,0),h+QPointF(13,0),"CENTER",256,"CENTER");
        line(h-QPointF(0,13),h+QPointF(0,13),"CENTER",256,"CENTER");
    }
    circ(QPointF(80,50),25,"PART");
    line(QPointF(48,50),QPointF(112,50),"CENTER",256,"CENTER");
    line(QPointF(80,18),QPointF(80,82),"CENTER",256,"CENTER");
    auto dim=[&](QPointF p1,QPointF p2,QPointF pos,int style){
        Ent e; e.type=Ent::E_DIM; e.a=p1; e.b=p2; e.c=pos; e.dimStyle=style; e.h=2.5; mk(e,"DIM"); };
    dim(QPointF(0,0),QPointF(160,0),QPointF(80,-18),0);
    dim(QPointF(160,0),QPointF(160,100),QPointF(180,50),1);
    dim(QPointF(20,20),QPointF(20,80),QPointF(-16,50),1);
    dim(QPointF(20,20),QPointF(140,20),QPointF(80,112),0);
    Ent tx; tx.type=Ent::E_TEXT; tx.a=QPointF(0,-34); tx.h=6; tx.text="FLANGE PLATE  —  SCALE 1:1";
    mk(tx,"TEXT");
    Ent tx2; tx2.type=Ent::E_TEXT; tx2.a=QPointF(0,-43); tx2.h=3.5; tx2.color=8;
    tx2.text="MiniCAD R14 sample drawing  ·  try TRIM on the bore, CHAMFER the plate corners, or SCRIPT a .scr";
    mk(tx2,"TEXT");
    d.groups["HOLES"]=holes;
    d.curLayer="0"; d.modified=false;
    ed->cv->zoomExtents(false);
    View v; v.name="PLATE"; v.c=ed->cv->center; v.s=ed->cv->scale;
    d.views["PLATE"]=v;
    ed->echo("MiniCAD R14 — miniature AutoCAD-style drafter.  Type HELP or press F1.","cmd");
    ed->echo("Sample flange loaded (group HOLES, view PLATE). Wheel = zoom · middle-drag = pan · right-click = Enter.","dim");
    ed->echo("Try:  L  ·  C  ·  TRIM  ·  CHAMFER D 8 8  ·  SCRIPT  ·  SAVE drawing.dxf","dim");
    ed->syncUi();
}
int main(int argc,char** argv){
    QApplication::setAttribute(Qt::AA_EnableHighDpiScaling);
    QApplication::setAttribute(Qt::AA_UseHighDpiPixmaps);
    QApplication app(argc,argv);
    app.setStyle(QStyleFactory::create("Fusion"));
    QPalette pal=app.palette();
    pal.setColor(QPalette::Window,QColor("#f3f4f6"));
    pal.setColor(QPalette::Button,QColor("#f3f4f6"));
    pal.setColor(QPalette::Base,QColor("#ffffff"));
    pal.setColor(QPalette::Highlight,QColor("#2f7bff"));
    pal.setColor(QPalette::HighlightedText,QColor("#ffffff"));
    pal.setColor(QPalette::ToolTipBase,QColor("#1c2128"));
    pal.setColor(QPalette::ToolTipText,QColor("#e6edf3"));
    app.setPalette(pal);
    app.setStyleSheet(
        "QScrollBar:vertical{background:#eceef1;width:10px;margin:0;}"
        "QScrollBar::handle:vertical{background:#c3c9d1;border-radius:5px;min-height:24px;}"
        "QScrollBar::handle:vertical:hover{background:#a9b2bd;}"
        "QScrollBar::add-line:vertical,QScrollBar::sub-line:vertical{height:0;}"
        "QScrollBar:horizontal{background:#eceef1;height:10px;margin:0;}"
        "QScrollBar::handle:horizontal{background:#c3c9d1;border-radius:5px;min-width:24px;}"
        "QScrollBar::handle:horizontal:hover{background:#a9b2bd;}"
        "QScrollBar::add-line:horizontal,QScrollBar::sub-line:horizontal{width:0;}"
        "QToolTip{border:1px solid #39424e;padding:4px;}"
        "QMenu{background:#fbfcfd;}QMenu::item:selected{background:#dbe8ff;color:#111;}");
    MainWindow w;
    w.show();
    QStringList args=app.arguments().mid(1);
    bool opened=false;
    for(const QString& a:args){
        if(a.endsWith(".scr",Qt::CaseInsensitive)){ w.ed->runScriptFile(a); opened=true; }
        else { w.ed->openFile(a); opened=true; }
    }
    if(!opened) seedDemo(w.ed);
    w.ed->syncUi();
    w.cv->setFocus();
    return app.exec();
}
#include <functional>
