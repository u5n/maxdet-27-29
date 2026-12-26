import Cover.Sieve

namespace Upper29.Cover.Ends
set_option maxHeartbeats 100000000
set_option maxRecDepth 25000

theorem first_table : squareTable firstRadix firstBits = true := by decide +kernel

theorem second_table : squareTable secondRadix secondBits = true := by decide +kernel

end Upper29.Cover.Ends
