import Cover.DirectCorrect
import Cover.Packets.J100
import Cover.Sheets.H4798
import Cover.Sheets.H4801
import Cover.Sheets.H4803
import Cover.Sheets.H4805
import Cover.Sheets.H4814
import Cover.Sheets.H4816
import Cover.Sheets.H4821
import Cover.Sheets.H4827
import Cover.Sheets.H4830
import Cover.Sheets.H4833
import Cover.Sheets.H4836
import Cover.Sheets.H4839
import Cover.Sheets.H4842

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready4800 : p4800.census s4800 2 2 4 = true := by apply Direct.header; decide +kernel
theorem end4800 : p4800.tail s4800 = true := by apply Direct.footer; decide +kernel
theorem ready4801 : p4801.census s4801 4 2 8 = true := by apply Direct.header; decide +kernel
theorem end4801 : p4801.tail s4801 = true := by apply Direct.footer; decide +kernel
theorem ready4802 : p4802.census s4802 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end4802 : p4802.tail s4802 = true := by apply Direct.footer; decide +kernel
theorem ready4803 : p4803.census s4803 2 2 4 = true := by apply Direct.header; decide +kernel
theorem end4803 : p4803.tail s4803 = true := by apply Direct.footer; decide +kernel
theorem ready4804 : p4804.census s4804 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end4804 : p4804.tail s4804 = true := by apply Direct.footer; decide +kernel
theorem ready4805 : p4805.census s4805 13 1 13 = true := by apply Direct.header; decide +kernel
theorem end4805 : p4805.tail s4805 = true := by apply Direct.footer; decide +kernel
theorem ready4806 : p4806.census s4806 6 2 8 = true := by apply Direct.header; decide +kernel
theorem end4806 : p4806.tail s4806 = true := by apply Direct.footer; decide +kernel
theorem ready4814 : p4814.census s4814 2 2 4 = true := by apply Direct.header; decide +kernel
theorem end4814 : p4814.tail s4814 = true := by apply Direct.footer; decide +kernel
theorem ready4816 : p4816.census s4816 2 2 4 = true := by apply Direct.header; decide +kernel
theorem end4816 : p4816.tail s4816 = true := by apply Direct.footer; decide +kernel
theorem ready4823 : p4823.census s4823 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end4823 : p4823.tail s4823 = true := by apply Direct.footer; decide +kernel
theorem ready4827 : p4827.census s4827 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end4827 : p4827.tail s4827 = true := by apply Direct.footer; decide +kernel
theorem ready4828 : p4828.census s4828 2 2 3 = true := by apply Direct.header; decide +kernel
theorem end4828 : p4828.tail s4828 = true := by apply Direct.footer; decide +kernel
theorem ready4829 : p4829.census s4829 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end4829 : p4829.tail s4829 = true := by apply Direct.footer; decide +kernel
theorem ready4831 : p4831.census s4831 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end4831 : p4831.tail s4831 = true := by apply Direct.footer; decide +kernel
theorem ready4833 : p4833.census s4833 2 2 3 = true := by apply Direct.header; decide +kernel
theorem end4833 : p4833.tail s4833 = true := by apply Direct.footer; decide +kernel
theorem ready4834 : p4834.census s4834 2 1 2 = true := by apply Direct.header; decide +kernel
theorem end4834 : p4834.tail s4834 = true := by apply Direct.footer; decide +kernel
theorem ready4836 : p4836.census s4836 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end4836 : p4836.tail s4836 = true := by apply Direct.footer; decide +kernel
theorem ready4838 : p4838.census s4838 2 2 3 = true := by apply Direct.header; decide +kernel
theorem end4838 : p4838.tail s4838 = true := by apply Direct.footer; decide +kernel
theorem ready4839 : p4839.census s4839 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end4839 : p4839.tail s4839 = true := by apply Direct.footer; decide +kernel
theorem ready4841 : p4841.census s4841 6 3 14 = true := by apply Direct.header; decide +kernel
theorem end4841 : p4841.tail s4841 = true := by apply Direct.footer; decide +kernel
theorem ready4842 : p4842.census s4842 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end4842 : p4842.tail s4842 = true := by apply Direct.footer; decide +kernel
theorem ready4843 : p4843.census s4843 6 2 10 = true := by apply Direct.header; decide +kernel
theorem end4843 : p4843.tail s4843 = true := by apply Direct.footer; decide +kernel
theorem ready4844 : p4844.census s4844 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end4844 : p4844.tail s4844 = true := by apply Direct.footer; decide +kernel
theorem ready4845 : p4845.census s4845 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end4845 : p4845.tail s4845 = true := by apply Direct.footer; decide +kernel

end Upper29.Cover.Ends.Fast
