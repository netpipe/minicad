QT       += core gui widgets
CONFIG   += c++14      # the code needs C++14 (Qt 5.12 defaults to C++11 on some compilers, e.g. clang on macOS)
TARGET    = minicad
DEFINES  += QT_DEPRECATED_WARNINGS

SOURCES += \
    main.cpp

# Default rules for deployment.
qnx: target.path = /tmp/$${TARGET}/bin
else: unix:!android: target.path = /opt/$${TARGET}/bin
!isEmpty(target.path): INSTALLS += target
