import Cover.Census
import Cover.Packets.J164
import Cover.Sheets.H7872
import Cover.Sheets.H7874
import Cover.Sheets.H7876
import Cover.Sheets.H7879
import Cover.Sheets.H7882
import Cover.Sheets.H7884
import Cover.Sheets.H7888
import Cover.Sheets.H7889
import Cover.Sheets.H7903
import Cover.Sheets.H7906
import Cover.Sheets.H7908
import Cover.Sheets.H7909
import Cover.Sheets.H7912
import Cover.Sheets.H7914
import Cover.Sheets.H7916

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready7872 : p7872.census s7872 21 14 122 = true := by decide +kernel
theorem end7872 : p7872.tail s7872 = true := by decide +kernel
theorem ready7874 : p7874.census s7874 16 3 34 = true := by decide +kernel
theorem end7874 : p7874.tail s7874 = true := by decide +kernel
theorem ready7875 : p7875.census s7875 0 0 0 = true := by decide +kernel
theorem end7875 : p7875.tail s7875 = true := by decide +kernel
theorem ready7876 : p7876.census s7876 18 2 36 = true := by decide +kernel
theorem end7876 : p7876.tail s7876 = true := by decide +kernel
theorem ready7879 : p7879.census s7879 3 1 3 = true := by decide +kernel
theorem end7879 : p7879.tail s7879 = true := by decide +kernel
theorem ready7882 : p7882.census s7882 0 0 0 = true := by decide +kernel
theorem end7882 : p7882.tail s7882 = true := by decide +kernel
theorem ready7884 : p7884.census s7884 0 0 0 = true := by decide +kernel
theorem end7884 : p7884.tail s7884 = true := by decide +kernel
theorem ready7888 : p7888.census s7888 0 0 0 = true := by decide +kernel
theorem end7888 : p7888.tail s7888 = true := by decide +kernel
theorem ready7889 : p7889.census s7889 0 0 0 = true := by decide +kernel
theorem end7889 : p7889.tail s7889 = true := by decide +kernel
theorem ready7903 : p7903.census s7903 4 4 16 = true := by decide +kernel
theorem end7903 : p7903.tail s7903 = true := by decide +kernel
theorem ready7906 : p7906.census s7906 0 0 0 = true := by decide +kernel
theorem end7906 : p7906.tail s7906 = true := by decide +kernel
theorem ready7908 : p7908.census s7908 0 0 0 = true := by decide +kernel
theorem end7908 : p7908.tail s7908 = true := by decide +kernel
theorem ready7909 : p7909.census s7909 2 2 4 = true := by decide +kernel
theorem end7909 : p7909.tail s7909 = true := by decide +kernel
theorem ready7912 : p7912.census s7912 0 0 0 = true := by decide +kernel
theorem end7912 : p7912.tail s7912 = true := by decide +kernel
theorem ready7915 : p7915.census s7915 0 0 0 = true := by decide +kernel
theorem end7915 : p7915.tail s7915 = true := by decide +kernel
theorem ready7916 : p7916.census s7916 0 0 0 = true := by decide +kernel
theorem end7916 : p7916.tail s7916 = true := by decide +kernel
theorem ready7917 : p7917.census s7917 1 1 1 = true := by decide +kernel
theorem end7917 : p7917.tail s7917 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
