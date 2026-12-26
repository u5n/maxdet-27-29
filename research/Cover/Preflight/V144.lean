import Cover.DirectCorrect
import Cover.Packets.J144
import Cover.Sheets.H6911
import Cover.Sheets.H6913
import Cover.Sheets.H6914
import Cover.Sheets.H6915
import Cover.Sheets.H6918
import Cover.Sheets.H6920
import Cover.Sheets.H6925
import Cover.Sheets.H6929
import Cover.Sheets.H6930
import Cover.Sheets.H6931
import Cover.Sheets.H6932
import Cover.Sheets.H6935
import Cover.Sheets.H6936
import Cover.Sheets.H6939
import Cover.Sheets.H6940
import Cover.Sheets.H6942
import Cover.Sheets.H6943
import Cover.Sheets.H6945
import Cover.Sheets.H6947
import Cover.Sheets.H6949
import Cover.Sheets.H6951
import Cover.Sheets.H6953
import Cover.Sheets.H6955
import Cover.Sheets.H6956
import Cover.Sheets.H6957
import Cover.Sheets.H6958
import Cover.Sheets.H6959

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready6912 : p6912.census s6912 78 17 460 = true := by apply Direct.header; decide +kernel
theorem ready6913 : p6913.census s6913 3 2 4 = true := by apply Direct.header; decide +kernel
theorem end6913 : p6913.tail s6913 = true := by apply Direct.footer; decide +kernel
theorem ready6914 : p6914.census s6914 331 72 7426 = true := by apply Direct.header; decide +kernel
theorem ready6915 : p6915.census s6915 182 41 2505 = true := by apply Direct.header; decide +kernel
theorem ready6916 : p6916.census s6916 3 3 6 = true := by apply Direct.header; decide +kernel
theorem end6916 : p6916.tail s6916 = true := by apply Direct.footer; decide +kernel
theorem ready6919 : p6919.census s6919 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end6919 : p6919.tail s6919 = true := by apply Direct.footer; decide +kernel
theorem ready6920 : p6920.census s6920 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end6920 : p6920.tail s6920 = true := by apply Direct.footer; decide +kernel
theorem ready6925 : p6925.census s6925 19 13 160 = true := by apply Direct.header; decide +kernel
theorem end6925 : p6925.tail s6925 = true := by apply Direct.footer; decide +kernel
theorem ready6929 : p6929.census s6929 2 2 4 = true := by apply Direct.header; decide +kernel
theorem end6929 : p6929.tail s6929 = true := by apply Direct.footer; decide +kernel
theorem ready6930 : p6930.census s6930 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end6930 : p6930.tail s6930 = true := by apply Direct.footer; decide +kernel
theorem ready6931 : p6931.census s6931 3 3 9 = true := by apply Direct.header; decide +kernel
theorem end6931 : p6931.tail s6931 = true := by apply Direct.footer; decide +kernel
theorem ready6932 : p6932.census s6932 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end6932 : p6932.tail s6932 = true := by apply Direct.footer; decide +kernel
theorem ready6935 : p6935.census s6935 172 44 3368 = true := by apply Direct.header; decide +kernel
theorem ready6936 : p6936.census s6936 135 35 2012 = true := by apply Direct.header; decide +kernel
theorem ready6939 : p6939.census s6939 59 12 222 = true := by apply Direct.header; decide +kernel
theorem ready6940 : p6940.census s6940 40 14 308 = true := by apply Direct.header; decide +kernel
theorem ready6942 : p6942.census s6942 212 39 2728 = true := by apply Direct.header; decide +kernel
theorem ready6943 : p6943.census s6943 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end6943 : p6943.tail s6943 = true := by apply Direct.footer; decide +kernel
theorem ready6944 : p6944.census s6944 139 22 957 = true := by apply Direct.header; decide +kernel
theorem ready6946 : p6946.census s6946 3 2 5 = true := by apply Direct.header; decide +kernel
theorem end6946 : p6946.tail s6946 = true := by apply Direct.footer; decide +kernel
theorem ready6947 : p6947.census s6947 24 11 180 = true := by apply Direct.header; decide +kernel
theorem end6947 : p6947.tail s6947 = true := by apply Direct.footer; decide +kernel
theorem ready6948 : p6948.census s6948 36 8 109 = true := by apply Direct.header; decide +kernel
theorem end6948 : p6948.tail s6948 = true := by apply Direct.footer; decide +kernel
theorem ready6949 : p6949.census s6949 22 4 30 = true := by apply Direct.header; decide +kernel
theorem end6949 : p6949.tail s6949 = true := by apply Direct.footer; decide +kernel
theorem ready6951 : p6951.census s6951 14 7 64 = true := by apply Direct.header; decide +kernel
theorem end6951 : p6951.tail s6951 = true := by apply Direct.footer; decide +kernel
theorem ready6953 : p6953.census s6953 9 2 12 = true := by apply Direct.header; decide +kernel
theorem end6953 : p6953.tail s6953 = true := by apply Direct.footer; decide +kernel
theorem ready6954 : p6954.census s6954 7 2 11 = true := by apply Direct.header; decide +kernel
theorem end6954 : p6954.tail s6954 = true := by apply Direct.footer; decide +kernel
theorem ready6955 : p6955.census s6955 70 17 379 = true := by apply Direct.header; decide +kernel
theorem ready6956 : p6956.census s6956 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end6956 : p6956.tail s6956 = true := by apply Direct.footer; decide +kernel
theorem ready6957 : p6957.census s6957 59 16 347 = true := by apply Direct.header; decide +kernel
theorem ready6958 : p6958.census s6958 10 5 23 = true := by apply Direct.header; decide +kernel
theorem end6958 : p6958.tail s6958 = true := by apply Direct.footer; decide +kernel
theorem ready6959 : p6959.census s6959 36 5 77 = true := by apply Direct.header; decide +kernel
theorem end6959 : p6959.tail s6959 = true := by apply Direct.footer; decide +kernel

end Upper29.Cover.Ends.Fast
