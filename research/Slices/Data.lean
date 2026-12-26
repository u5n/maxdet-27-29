import Slices.Data.P000
import Slices.Data.P001
import Slices.Data.P002
import Slices.Data.P003
import Slices.Data.P004
import Slices.Data.P005
import Slices.Data.P006
import Slices.Data.P007
import Slices.Data.P008
import Slices.Data.P009
import Slices.Data.P010
import Slices.Data.P011
import Slices.Data.P012
import Slices.Data.P013
import Slices.Data.P014
import Slices.Data.P015
import Slices.Data.P016
import Slices.Data.P017
import Slices.Data.P018
import Slices.Data.P019
import Slices.Data.P020
import Slices.Data.P021
import Slices.Data.P022
import Slices.Data.P023

namespace Slices.Data

def checked : List {a : Slice // a.ok = true} :=
  P000 ++
  P001 ++
  P002 ++
  P003 ++
  P004 ++
  P005 ++
  P006 ++
  P007 ++
  P008 ++
  P009 ++
  P010 ++
  P011 ++
  P012 ++
  P013 ++
  P014 ++
  P015 ++
  P016 ++
  P017 ++
  P018 ++
  P019 ++
  P020 ++
  P021 ++
  P022 ++
  P023

set_option maxRecDepth 4000 in
theorem count : (checked.map (fun a => a.1.width)).sum = 1059191 := by
  decide +kernel

end Slices.Data
