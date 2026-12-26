import Cover.Census
import Cover.Packets.J160
import Cover.Sheets.H7680
import Cover.Sheets.H7682
import Cover.Sheets.H7684
import Cover.Sheets.H7700
import Cover.Sheets.H7703
import Cover.Sheets.H7704
import Cover.Sheets.H7706
import Cover.Sheets.H7708
import Cover.Sheets.H7709
import Cover.Sheets.H7712
import Cover.Sheets.H7713
import Cover.Sheets.H7717
import Cover.Sheets.H7720
import Cover.Sheets.H7723
import Cover.Sheets.H7724
import Cover.Sheets.H7725

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready7681 : p7681.census s7681 80 13 473 = true := by decide +kernel
theorem ready7682 : p7682.census s7682 10 5 30 = true := by decide +kernel
theorem end7682 : p7682.tail s7682 = true := by decide +kernel
theorem ready7683 : p7683.census s7683 4 3 10 = true := by decide +kernel
theorem end7683 : p7683.tail s7683 = true := by decide +kernel
theorem ready7685 : p7685.census s7685 0 0 0 = true := by decide +kernel
theorem end7685 : p7685.tail s7685 = true := by decide +kernel
theorem ready7701 : p7701.census s7701 0 0 0 = true := by decide +kernel
theorem end7701 : p7701.tail s7701 = true := by decide +kernel
theorem ready7703 : p7703.census s7703 0 0 0 = true := by decide +kernel
theorem end7703 : p7703.tail s7703 = true := by decide +kernel
theorem ready7705 : p7705.census s7705 0 0 0 = true := by decide +kernel
theorem end7705 : p7705.tail s7705 = true := by decide +kernel
theorem ready7706 : p7706.census s7706 0 0 0 = true := by decide +kernel
theorem end7706 : p7706.tail s7706 = true := by decide +kernel
theorem ready7708 : p7708.census s7708 0 0 0 = true := by decide +kernel
theorem end7708 : p7708.tail s7708 = true := by decide +kernel
theorem ready7709 : p7709.census s7709 1 1 1 = true := by decide +kernel
theorem end7709 : p7709.tail s7709 = true := by decide +kernel
theorem ready7712 : p7712.census s7712 0 0 0 = true := by decide +kernel
theorem end7712 : p7712.tail s7712 = true := by decide +kernel
theorem ready7713 : p7713.census s7713 0 0 0 = true := by decide +kernel
theorem end7713 : p7713.tail s7713 = true := by decide +kernel
theorem ready7717 : p7717.census s7717 6 4 15 = true := by decide +kernel
theorem end7717 : p7717.tail s7717 = true := by decide +kernel
theorem ready7718 : p7718.census s7718 1 1 1 = true := by decide +kernel
theorem end7718 : p7718.tail s7718 = true := by decide +kernel
theorem ready7719 : p7719.census s7719 1 1 1 = true := by decide +kernel
theorem end7719 : p7719.tail s7719 = true := by decide +kernel
theorem ready7720 : p7720.census s7720 1 1 1 = true := by decide +kernel
theorem end7720 : p7720.tail s7720 = true := by decide +kernel
theorem ready7722 : p7722.census s7722 2 1 2 = true := by decide +kernel
theorem end7722 : p7722.tail s7722 = true := by decide +kernel
theorem ready7723 : p7723.census s7723 2 2 4 = true := by decide +kernel
theorem end7723 : p7723.tail s7723 = true := by decide +kernel
theorem ready7724 : p7724.census s7724 0 0 0 = true := by decide +kernel
theorem end7724 : p7724.tail s7724 = true := by decide +kernel
theorem ready7725 : p7725.census s7725 0 0 0 = true := by decide +kernel
theorem end7725 : p7725.tail s7725 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
