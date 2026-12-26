import Cover.Census
import Cover.Packets.J018
import Cover.Sheets.H0864
import Cover.Sheets.H0866
import Cover.Sheets.H0868
import Cover.Sheets.H0870
import Cover.Sheets.H0871
import Cover.Sheets.H0875
import Cover.Sheets.H0878
import Cover.Sheets.H0881
import Cover.Sheets.H0885
import Cover.Sheets.H0890
import Cover.Sheets.H0892
import Cover.Sheets.H0894
import Cover.Sheets.H0898
import Cover.Sheets.H0900
import Cover.Sheets.H0907
import Cover.Sheets.H0911

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready0864 : p0864.census s0864 2 1 2 = true := by decide +kernel
theorem end0864 : p0864.tail s0864 = true := by decide +kernel
theorem ready0865 : p0865.census s0865 4 4 10 = true := by decide +kernel
theorem end0865 : p0865.tail s0865 = true := by decide +kernel
theorem ready0866 : p0866.census s0866 4 4 16 = true := by decide +kernel
theorem end0866 : p0866.tail s0866 = true := by decide +kernel
theorem ready0867 : p0867.census s0867 23 1 23 = true := by decide +kernel
theorem end0867 : p0867.tail s0867 = true := by decide +kernel
theorem ready0868 : p0868.census s0868 2 2 4 = true := by decide +kernel
theorem end0868 : p0868.tail s0868 = true := by decide +kernel
theorem ready0870 : p0870.census s0870 255 56 2794 = true := by decide +kernel
theorem ready0871 : p0871.census s0871 5 1 5 = true := by decide +kernel
theorem end0871 : p0871.tail s0871 = true := by decide +kernel
theorem ready0876 : p0876.census s0876 17 6 47 = true := by decide +kernel
theorem end0876 : p0876.tail s0876 = true := by decide +kernel
theorem ready0878 : p0878.census s0878 3 3 6 = true := by decide +kernel
theorem end0878 : p0878.tail s0878 = true := by decide +kernel
theorem ready0879 : p0879.census s0879 1 1 1 = true := by decide +kernel
theorem end0879 : p0879.tail s0879 = true := by decide +kernel
theorem ready0883 : p0883.census s0883 8 8 64 = true := by decide +kernel
theorem end0883 : p0883.tail s0883 = true := by decide +kernel
theorem ready0884 : p0884.census s0884 2 1 2 = true := by decide +kernel
theorem end0884 : p0884.tail s0884 = true := by decide +kernel
theorem ready0886 : p0886.census s0886 1 1 1 = true := by decide +kernel
theorem end0886 : p0886.tail s0886 = true := by decide +kernel
theorem ready0890 : p0890.census s0890 0 0 0 = true := by decide +kernel
theorem end0890 : p0890.tail s0890 = true := by decide +kernel
theorem ready0892 : p0892.census s0892 0 0 0 = true := by decide +kernel
theorem end0892 : p0892.tail s0892 = true := by decide +kernel
theorem ready0893 : p0893.census s0893 2 2 4 = true := by decide +kernel
theorem end0893 : p0893.tail s0893 = true := by decide +kernel
theorem ready0894 : p0894.census s0894 2 2 4 = true := by decide +kernel
theorem end0894 : p0894.tail s0894 = true := by decide +kernel
theorem ready0895 : p0895.census s0895 0 0 0 = true := by decide +kernel
theorem end0895 : p0895.tail s0895 = true := by decide +kernel
theorem ready0898 : p0898.census s0898 6 6 28 = true := by decide +kernel
theorem end0898 : p0898.tail s0898 = true := by decide +kernel
theorem ready0900 : p0900.census s0900 1 1 1 = true := by decide +kernel
theorem end0900 : p0900.tail s0900 = true := by decide +kernel
theorem ready0901 : p0901.census s0901 4 4 16 = true := by decide +kernel
theorem end0901 : p0901.tail s0901 = true := by decide +kernel
theorem ready0907 : p0907.census s0907 0 0 0 = true := by decide +kernel
theorem end0907 : p0907.tail s0907 = true := by decide +kernel
theorem ready0911 : p0911.census s0911 0 0 0 = true := by decide +kernel
theorem end0911 : p0911.tail s0911 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
