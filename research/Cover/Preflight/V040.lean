import Cover.DirectCorrect
import Cover.Packets.J040
import Cover.Sheets.H1920
import Cover.Sheets.H1928
import Cover.Sheets.H1932
import Cover.Sheets.H1939
import Cover.Sheets.H1943
import Cover.Sheets.H1953
import Cover.Sheets.H1957
import Cover.Sheets.H1959
import Cover.Sheets.H1961
import Cover.Sheets.H1963
import Cover.Sheets.H1965
import Cover.Sheets.H1966
import Cover.Sheets.H1967

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready1920 : p1920.census s1920 54 11 154 = true := by apply Direct.header; decide +kernel
theorem end1920 : p1920.tail s1920 = true := by apply Direct.footer; decide +kernel
theorem ready1929 : p1929.census s1929 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end1929 : p1929.tail s1929 = true := by apply Direct.footer; decide +kernel
theorem ready1930 : p1930.census s1930 15 2 28 = true := by apply Direct.header; decide +kernel
theorem end1930 : p1930.tail s1930 = true := by apply Direct.footer; decide +kernel
theorem ready1932 : p1932.census s1932 20 20 283 = true := by apply Direct.header; decide +kernel
theorem ready1939 : p1939.census s1939 39 26 452 = true := by apply Direct.header; decide +kernel
theorem ready1943 : p1943.census s1943 11 7 40 = true := by apply Direct.header; decide +kernel
theorem end1943 : p1943.tail s1943 = true := by apply Direct.footer; decide +kernel
theorem ready1953 : p1953.census s1953 10 4 37 = true := by apply Direct.header; decide +kernel
theorem end1953 : p1953.tail s1953 = true := by apply Direct.footer; decide +kernel
theorem ready1957 : p1957.census s1957 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end1957 : p1957.tail s1957 = true := by apply Direct.footer; decide +kernel
theorem ready1958 : p1958.census s1958 7 1 7 = true := by apply Direct.header; decide +kernel
theorem end1958 : p1958.tail s1958 = true := by apply Direct.footer; decide +kernel
theorem ready1959 : p1959.census s1959 2 2 4 = true := by apply Direct.header; decide +kernel
theorem end1959 : p1959.tail s1959 = true := by apply Direct.footer; decide +kernel
theorem ready1960 : p1960.census s1960 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end1960 : p1960.tail s1960 = true := by apply Direct.footer; decide +kernel
theorem ready1961 : p1961.census s1961 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end1961 : p1961.tail s1961 = true := by apply Direct.footer; decide +kernel
theorem ready1963 : p1963.census s1963 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end1963 : p1963.tail s1963 = true := by apply Direct.footer; decide +kernel
theorem ready1964 : p1964.census s1964 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end1964 : p1964.tail s1964 = true := by apply Direct.footer; decide +kernel
theorem ready1965 : p1965.census s1965 82 7 217 = true := by apply Direct.header; decide +kernel
theorem end1965 : p1965.tail s1965 = true := by apply Direct.footer; decide +kernel
theorem ready1966 : p1966.census s1966 42 4 88 = true := by apply Direct.header; decide +kernel
theorem end1966 : p1966.tail s1966 = true := by apply Direct.footer; decide +kernel
theorem ready1967 : p1967.census s1967 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end1967 : p1967.tail s1967 = true := by apply Direct.footer; decide +kernel

end Upper29.Cover.Ends.Fast
