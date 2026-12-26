import Cover.DirectCorrect
import Cover.Packets.J042
import Cover.Sheets.H2017
import Cover.Sheets.H2021
import Cover.Sheets.H2022
import Cover.Sheets.H2025
import Cover.Sheets.H2028
import Cover.Sheets.H2029
import Cover.Sheets.H2030
import Cover.Sheets.H2032
import Cover.Sheets.H2033
import Cover.Sheets.H2034
import Cover.Sheets.H2036
import Cover.Sheets.H2037
import Cover.Sheets.H2038
import Cover.Sheets.H2039
import Cover.Sheets.H2040
import Cover.Sheets.H2041
import Cover.Sheets.H2043
import Cover.Sheets.H2045
import Cover.Sheets.H2048
import Cover.Sheets.H2049
import Cover.Sheets.H2050
import Cover.Sheets.H2053
import Cover.Sheets.H2054
import Cover.Sheets.H2055
import Cover.Sheets.H2057
import Cover.Sheets.H2058
import Cover.Sheets.H2060
import Cover.Sheets.H2062

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready2017 : p2017.census s2017 24 3 32 = true := by apply Direct.header; decide +kernel
theorem end2017 : p2017.tail s2017 = true := by apply Direct.footer; decide +kernel
theorem ready2021 : p2021.census s2021 2 1 2 = true := by apply Direct.header; decide +kernel
theorem end2021 : p2021.tail s2021 = true := by apply Direct.footer; decide +kernel
theorem ready2022 : p2022.census s2022 3 1 3 = true := by apply Direct.header; decide +kernel
theorem end2022 : p2022.tail s2022 = true := by apply Direct.footer; decide +kernel
theorem ready2023 : p2023.census s2023 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end2023 : p2023.tail s2023 = true := by apply Direct.footer; decide +kernel
theorem ready2024 : p2024.census s2024 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end2024 : p2024.tail s2024 = true := by apply Direct.footer; decide +kernel
theorem ready2025 : p2025.census s2025 6 3 10 = true := by apply Direct.header; decide +kernel
theorem end2025 : p2025.tail s2025 = true := by apply Direct.footer; decide +kernel
theorem ready2026 : p2026.census s2026 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end2026 : p2026.tail s2026 = true := by apply Direct.footer; decide +kernel
theorem ready2028 : p2028.census s2028 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end2028 : p2028.tail s2028 = true := by apply Direct.footer; decide +kernel
theorem ready2029 : p2029.census s2029 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end2029 : p2029.tail s2029 = true := by apply Direct.footer; decide +kernel
theorem ready2030 : p2030.census s2030 10 3 15 = true := by apply Direct.header; decide +kernel
theorem end2030 : p2030.tail s2030 = true := by apply Direct.footer; decide +kernel
theorem ready2031 : p2031.census s2031 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end2031 : p2031.tail s2031 = true := by apply Direct.footer; decide +kernel
theorem ready2032 : p2032.census s2032 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end2032 : p2032.tail s2032 = true := by apply Direct.footer; decide +kernel
theorem ready2033 : p2033.census s2033 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end2033 : p2033.tail s2033 = true := by apply Direct.footer; decide +kernel
theorem ready2035 : p2035.census s2035 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end2035 : p2035.tail s2035 = true := by apply Direct.footer; decide +kernel
theorem ready2036 : p2036.census s2036 41 25 506 = true := by apply Direct.header; decide +kernel
theorem ready2037 : p2037.census s2037 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end2037 : p2037.tail s2037 = true := by apply Direct.footer; decide +kernel
theorem ready2038 : p2038.census s2038 7 2 8 = true := by apply Direct.header; decide +kernel
theorem end2038 : p2038.tail s2038 = true := by apply Direct.footer; decide +kernel
theorem ready2039 : p2039.census s2039 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end2039 : p2039.tail s2039 = true := by apply Direct.footer; decide +kernel
theorem ready2040 : p2040.census s2040 236 26 1067 = true := by apply Direct.header; decide +kernel
theorem ready2042 : p2042.census s2042 3 2 4 = true := by apply Direct.header; decide +kernel
theorem end2042 : p2042.tail s2042 = true := by apply Direct.footer; decide +kernel
theorem ready2043 : p2043.census s2043 74 14 264 = true := by apply Direct.header; decide +kernel
theorem ready2044 : p2044.census s2044 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end2044 : p2044.tail s2044 = true := by apply Direct.footer; decide +kernel
theorem ready2045 : p2045.census s2045 4 4 12 = true := by apply Direct.header; decide +kernel
theorem end2045 : p2045.tail s2045 = true := by apply Direct.footer; decide +kernel
theorem ready2046 : p2046.census s2046 2 2 4 = true := by apply Direct.header; decide +kernel
theorem end2046 : p2046.tail s2046 = true := by apply Direct.footer; decide +kernel
theorem ready2048 : p2048.census s2048 2 1 2 = true := by apply Direct.header; decide +kernel
theorem end2048 : p2048.tail s2048 = true := by apply Direct.footer; decide +kernel
theorem ready2049 : p2049.census s2049 150 18 515 = true := by apply Direct.header; decide +kernel
theorem ready2050 : p2050.census s2050 3 1 3 = true := by apply Direct.header; decide +kernel
theorem end2050 : p2050.tail s2050 = true := by apply Direct.footer; decide +kernel
theorem ready2051 : p2051.census s2051 4 4 12 = true := by apply Direct.header; decide +kernel
theorem end2051 : p2051.tail s2051 = true := by apply Direct.footer; decide +kernel
theorem ready2053 : p2053.census s2053 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end2053 : p2053.tail s2053 = true := by apply Direct.footer; decide +kernel
theorem ready2054 : p2054.census s2054 28 4 64 = true := by apply Direct.header; decide +kernel
theorem end2054 : p2054.tail s2054 = true := by apply Direct.footer; decide +kernel
theorem ready2055 : p2055.census s2055 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end2055 : p2055.tail s2055 = true := by apply Direct.footer; decide +kernel
theorem ready2056 : p2056.census s2056 2 2 4 = true := by apply Direct.header; decide +kernel
theorem end2056 : p2056.tail s2056 = true := by apply Direct.footer; decide +kernel
theorem ready2057 : p2057.census s2057 15 1 15 = true := by apply Direct.header; decide +kernel
theorem end2057 : p2057.tail s2057 = true := by apply Direct.footer; decide +kernel
theorem ready2058 : p2058.census s2058 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end2058 : p2058.tail s2058 = true := by apply Direct.footer; decide +kernel
theorem ready2061 : p2061.census s2061 4 2 8 = true := by apply Direct.header; decide +kernel
theorem end2061 : p2061.tail s2061 = true := by apply Direct.footer; decide +kernel
theorem ready2062 : p2062.census s2062 8 4 20 = true := by apply Direct.header; decide +kernel
theorem end2062 : p2062.tail s2062 = true := by apply Direct.footer; decide +kernel

end Upper29.Cover.Ends.Fast
