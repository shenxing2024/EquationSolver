#pragma once

// 所有自绘控件共用同一组颜色和按界面比例缩放的圆角。半径以设计像素计。
#include <windows.h>

#include <objidl.h> // 在包含 GDI+ 前声明 PROPID。

#include <gdiplus.h>

#include <algorithm>
#include <cmath>

namespace ui {

// 自绘先完成整块内存位图再提交，避免控件先露出背景，再逐步出现边框和文字。
class BufferedPaint {
  public:
    BufferedPaint(HDC destination, const RECT& client)
        : target_(destination), width_(client.right), height_(client.bottom) {
        memory_ = CreateCompatibleDC(target_);
        if (memory_) {
            bitmap_ = CreateCompatibleBitmap(target_, width_, height_);
            if (bitmap_)
                previous_ = SelectObject(memory_, bitmap_);
        }
        saved_ = SaveDC(dc());
    }
    BufferedPaint(const BufferedPaint&) = delete;
    BufferedPaint& operator=(const BufferedPaint&) = delete;
    HDC dc() const {
        return previous_ ? memory_ : target_;
    }
    ~BufferedPaint() {
        if (saved_)
            RestoreDC(dc(), saved_);
        if (previous_) {
            BitBlt(target_, 0, 0, width_, height_, memory_, 0, 0, SRCCOPY);
            SelectObject(memory_, previous_);
        }
        if (bitmap_)
            DeleteObject(bitmap_);
        if (memory_)
            DeleteDC(memory_);
    }

  private:
    HDC target_, memory_{};
    int width_, height_, saved_{};
    HBITMAP bitmap_{};
    HGDIOBJ previous_{};
};

constexpr int kRadius = 9;
constexpr COLORREF kAccent = RGB(63, 104, 238);
constexpr COLORREF backgroundColor(bool dark) {
    return dark ? RGB(25, 27, 36) : RGB(244, 245, 247);
}
constexpr COLORREF panelColor(bool dark) {
    return dark ? RGB(36, 39, 51) : RGB(255, 255, 255);
}
constexpr COLORREF borderColor(bool dark) {
    return dark ? RGB(70, 76, 87) : RGB(205, 211, 220);
}
constexpr COLORREF popupColor(bool dark) {
    return dark ? RGB(57, 59, 70) : RGB(255, 255, 255);
}
inline Gdiplus::Color color(COLORREF rgb) {
    return Gdiplus::Color(255, GetRValue(rgb), GetGValue(rgb), GetBValue(rgb));
}
inline float strokeWidth(float scale) {
    return std::max(1.0f, std::round(scale));
}

// 路径沿描边中线内缩，保证上下、左右对称，四条边均完整落在控件内部。
inline void roundedPath(Gdiplus::GraphicsPath& path, const RECT& rect, float radius, float stroke) {
    const float left = rect.left + stroke / 2, top = rect.top + stroke / 2;
    const float right = rect.right - stroke / 2, bottom = rect.bottom - stroke / 2;
    const float diameter = std::min({2 * radius - stroke, right - left, bottom - top});
    if (diameter <= 0)
        return;
    path.AddArc(left, top, diameter, diameter, 180.0f, 90.0f);
    path.AddArc(right - diameter, top, diameter, diameter, 270.0f, 90.0f);
    path.AddArc(right - diameter, bottom - diameter, diameter, diameter, 0.0f, 90.0f);
    path.AddArc(left, bottom - diameter, diameter, diameter, 90.0f, 90.0f);
    path.CloseFigure();
}

inline void smooth(Gdiplus::Graphics& graphics) {
    graphics.SetSmoothingMode(Gdiplus::SmoothingModeAntiAlias);
    graphics.SetPixelOffsetMode(Gdiplus::PixelOffsetModeHalf);
}

inline void drawBox(HDC dc, const RECT& rect, float radius, COLORREF fill, COLORREF border, float stroke) {
    Gdiplus::Graphics graphics(dc);
    smooth(graphics);
    Gdiplus::GraphicsPath path;
    roundedPath(path, rect, radius, stroke);
    Gdiplus::SolidBrush brush(color(fill));
    graphics.FillPath(&brush, &path);
    if (stroke > 0) {
        Gdiplus::Pen pen(color(border), stroke);
        graphics.DrawPath(&pen, &path);
    }
}

// 内容与滚动条已画在内存位图里。只覆盖圆角外的像素，再沿同一路径描边；
// 不对普通子窗口设置锯齿状的系统裁剪区，避免缩放时露白、缺边。
inline void drawPanelFrame(HDC dc, const RECT& client, bool dark, float scale) {
    const float stroke = strokeWidth(scale);
    if (client.right <= stroke || client.bottom <= stroke)
        return;
    Gdiplus::Graphics graphics(dc);
    smooth(graphics);
    Gdiplus::GraphicsPath frame, corners(Gdiplus::FillModeAlternate);
    roundedPath(frame, client, kRadius * scale, stroke);
    corners.AddRectangle(Gdiplus::Rect(0, 0, client.right, client.bottom));
    corners.AddPath(&frame, FALSE);
    Gdiplus::SolidBrush outside(color(backgroundColor(dark)));
    graphics.FillPath(&outside, &corners);
    Gdiplus::Pen pen(color(borderColor(dark)), stroke);
    graphics.DrawPath(&pen, &frame);
}

// 题型列表、输入说明、求解过程和日志共用箭头和滑块画法。
inline void drawScrollbar(HDC dc, const RECT& bar, const RECT* thumb, bool dark, float scale) {
    Gdiplus::Graphics graphics(dc);
    smooth(graphics);
    Gdiplus::SolidBrush track(color(dark ? RGB(27, 30, 36) : RGB(250, 250, 250)));
    graphics.FillRectangle(&track,
                           Gdiplus::Rect(bar.left, bar.top, bar.right - bar.left, bar.bottom - bar.top));
    Gdiplus::SolidBrush accent(color(dark ? RGB(155, 160, 168) : RGB(105, 108, 112)));
    const float x = (bar.left + bar.right) * 0.5f;
    const float halfWidth = 4 * scale;
    for (bool up : {true, false}) {
        const float tip = up ? bar.top + 5 * scale : bar.bottom - 5 * scale;
        const float base = tip + (up ? 6 : -6) * scale;
        const Gdiplus::PointF triangle[]{{x, tip}, {x - halfWidth, base}, {x + halfWidth, base}};
        graphics.FillPolygon(&accent, triangle, 3);
    }
    if (thumb) {
        Gdiplus::GraphicsPath path;
        roundedPath(path, *thumb, (thumb->right - thumb->left) * 0.5f, 0);
        graphics.FillPath(&accent, &path);
    }
}

} // namespace ui
