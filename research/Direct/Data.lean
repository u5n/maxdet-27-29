import Direct.Data.D000
import Direct.Data.D001
import Direct.Data.D002
import Direct.Data.D003
import Direct.Data.D004
import Direct.Data.D005
import Direct.Data.D006
import Direct.Data.D007
import Direct.Data.D008
import Direct.Data.D009
import Direct.Data.D010
import Direct.Data.D011
import Direct.Data.D012
import Direct.Data.D013
import Direct.Data.D014
import Direct.Data.D015
import Direct.Data.D016
import Direct.Data.D017
import Direct.Data.D018
import Direct.Data.D019
import Direct.Data.D020
import Direct.Data.D021
import Direct.Data.D022
import Direct.Data.D023
import Direct.Data.D024
import Direct.Data.D025
import Direct.Data.D026
import Direct.Data.D027
import Direct.Data.D028
import Direct.Data.D029
import Direct.Data.D030
import Direct.Data.D031
import Direct.Data.D032
import Direct.Data.D033
import Direct.Data.D034
import Direct.Data.D035
import Direct.Data.D036
import Direct.Data.D037

namespace Direct.Data

def checked : List {a : Row // a.ok = true} :=
  D000 ++
  D001 ++
  D002 ++
  D003 ++
  D004 ++
  D005 ++
  D006 ++
  D007 ++
  D008 ++
  D009 ++
  D010 ++
  D011 ++
  D012 ++
  D013 ++
  D014 ++
  D015 ++
  D016 ++
  D017 ++
  D018 ++
  D019 ++
  D020 ++
  D021 ++
  D022 ++
  D023 ++
  D024 ++
  D025 ++
  D026 ++
  D027 ++
  D028 ++
  D029 ++
  D030 ++
  D031 ++
  D032 ++
  D033 ++
  D034 ++
  D035 ++
  D036 ++
  D037

set_option maxRecDepth 12000 in
theorem count : checked.length = 1801 := by
  decide +kernel

end Direct.Data
