import Pivot.Scan.P00
import Pivot.Scan.P01
import Pivot.Scan.P02
import Pivot.Scan.P03
import Pivot.Scan.P04
import Pivot.Scan.P05
import Pivot.Scan.P06
import Pivot.Scan.P07
import Pivot.Scan.P08
import Pivot.Scan.P09
import Pivot.Scan.P10
import Pivot.Scan.P11
import Pivot.Scan.P12
import Pivot.Scan.P13
import Pivot.Scan.P14
import Pivot.Scan.P15
import Pivot.Scan.P16
import Pivot.Scan.P17
import Pivot.Scan.P18
import Pivot.Scan.P19
import Pivot.Scan.P20
import Pivot.Scan.P21
import Pivot.Scan.P22
import Pivot.Scan.P23
import Pivot.Scan.P24
import Pivot.Scan.P25
import Pivot.Scan.P26
import Pivot.Scan.P27
import Pivot.Scan.P28
import Pivot.Scan.P29
import Pivot.Scan.P30
import Pivot.Scan.P31
import Pivot.Scan.P32
import Pivot.Scan.P33
import Pivot.Scan.P34
import Pivot.Scan.P35
import Pivot.Scan.P36
import Pivot.Scan.P37
import Pivot.Scan.P38
import Pivot.Scan.P39
import Pivot.Scan.P40
import Pivot.Scan.P41
import Pivot.Scan.P42
import Pivot.Scan.P43
import Pivot.Scan.P44
import Pivot.Scan.P45
import Pivot.Scan.P46
import Pivot.Scan.P47
import Pivot.Scan.P48
import Pivot.Scan.P49
import Pivot.Scan.P50
import Pivot.Scan.P51
import Pivot.Scan.P52
import Pivot.Scan.P53

namespace Pivot.Scalar
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

theorem checkedThree : (first.all fun x => first.all fun y =>
    alphabet.all fun z => three x y z) = true := by
  simp only [first,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    checked000,checked001,checked002,checked003,checked004,checked005,checked006,
    checked007,checked008,checked009,checked010,checked011,checked012,checked013,
    checked014,checked015,checked016,checked017,checked018,checked019,checked020,
    checked021,checked022,checked023,checked024,checked025,checked026,checked027]

theorem checked0XY : (alphabet.all fun z => first.all fun u =>
    alphabet.all fun v => line (-3) (-3) z u v) = true := by
  simp only [first,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    checked028,checked029,checked030,checked031,checked032,checked033,checked034,
    checked035,checked036,checked037,checked038,checked039,checked040,checked041,
    checked042,checked043,checked044,checked045,checked046,checked047,checked048,
    checked049,checked050,checked051,checked052,checked053,checked054,checked055,
    checked056,checked057,checked058,checked059,checked060,checked061,checked062,
    checked063,checked064,checked065,checked066,checked067,checked068,checked069,
    checked070,checked071,checked072,checked073,checked074,checked075,checked076,
    checked077,checked078,checked079,checked080,checked081,checked082,checked083,
    checked084,checked085,checked086,checked087,checked088,checked089,checked090,
    checked091,checked092,checked093,checked094,checked095,checked096,checked097,
    checked098,checked099,checked100,checked101,checked102,checked103,checked104,
    checked105,checked106,checked107,checked108,checked109,checked110,checked111,
    checked112,checked113,checked114,checked115,checked116,checked117,checked118,
    checked119,checked120,checked121,checked122,checked123,checked124,checked125]

theorem checked1XY : (alphabet.all fun z => first.all fun u =>
    alphabet.all fun v => line (-3) 1 z u v) = true := by
  simp only [first,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    checked126,checked127,checked128,checked129,checked130,checked131,checked132,
    checked133,checked134,checked135,checked136,checked137,checked138,checked139,
    checked140,checked141,checked142,checked143,checked144,checked145,checked146,
    checked147,checked148,checked149,checked150,checked151,checked152,checked153,
    checked154,checked155,checked156,checked157,checked158,checked159,checked160,
    checked161,checked162,checked163,checked164,checked165,checked166,checked167,
    checked168,checked169,checked170,checked171,checked172,checked173,checked174,
    checked175,checked176,checked177,checked178,checked179,checked180,checked181,
    checked182,checked183,checked184,checked185,checked186,checked187,checked188,
    checked189,checked190,checked191,checked192,checked193,checked194,checked195,
    checked196,checked197,checked198,checked199,checked200,checked201,checked202,
    checked203,checked204,checked205,checked206,checked207,checked208,checked209,
    checked210,checked211,checked212,checked213,checked214,checked215,checked216,
    checked217,checked218,checked219,checked220,checked221,checked222,checked223]

theorem checked2XY : (alphabet.all fun z => first.all fun u =>
    alphabet.all fun v => line 1 (-3) z u v) = true := by
  simp only [first,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    checked224,checked225,checked226,checked227,checked228,checked229,checked230,
    checked231,checked232,checked233,checked234,checked235,checked236,checked237,
    checked238,checked239,checked240,checked241,checked242,checked243,checked244,
    checked245,checked246,checked247,checked248,checked249,checked250,checked251,
    checked252,checked253,checked254,checked255,checked256,checked257,checked258,
    checked259,checked260,checked261,checked262,checked263,checked264,checked265,
    checked266,checked267,checked268,checked269,checked270,checked271,checked272,
    checked273,checked274,checked275,checked276,checked277,checked278,checked279,
    checked280,checked281,checked282,checked283,checked284,checked285,checked286,
    checked287,checked288,checked289,checked290,checked291,checked292,checked293,
    checked294,checked295,checked296,checked297,checked298,checked299,checked300,
    checked301,checked302,checked303,checked304,checked305,checked306,checked307,
    checked308,checked309,checked310,checked311,checked312,checked313,checked314,
    checked315,checked316,checked317,checked318,checked319,checked320,checked321]

theorem checked3XY : (alphabet.all fun z => first.all fun u =>
    alphabet.all fun v => line 1 1 z u v) = true := by
  simp only [first,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    checked322,checked323,checked324,checked325,checked326,checked327,checked328,
    checked329,checked330,checked331,checked332,checked333,checked334,checked335,
    checked336,checked337,checked338,checked339,checked340,checked341,checked342,
    checked343,checked344,checked345,checked346,checked347,checked348,checked349,
    checked350,checked351,checked352,checked353,checked354,checked355,checked356,
    checked357,checked358,checked359,checked360,checked361,checked362,checked363,
    checked364,checked365,checked366,checked367,checked368,checked369,checked370,
    checked371,checked372,checked373,checked374,checked375,checked376,checked377,
    checked378,checked379,checked380,checked381,checked382,checked383,checked384,
    checked385,checked386,checked387,checked388,checked389,checked390,checked391,
    checked392,checked393,checked394,checked395,checked396,checked397,checked398,
    checked399,checked400,checked401,checked402,checked403,checked404,checked405,
    checked406,checked407,checked408,checked409,checked410,checked411,checked412,
    checked413,checked414,checked415,checked416,checked417,checked418,checked419]

private theorem combine (f : Int → Int → Bool)
    (a : f (-3) (-3) = true) (b : f (-3) 1 = true) (c : f 1 (-3) = true) (d : f 1 1 = true) :
    (first.all fun x => first.all fun y => f x y) = true := by
  simp only [first,List.all_cons,List.all_nil,a,b,c,d,Bool.and_self]

theorem checkedFour : (first.all fun x => first.all fun y =>
    alphabet.all fun z => first.all fun u => alphabet.all fun v => line x y z u v) = true := by
  exact combine (fun x y => alphabet.all fun z =>
    first.all fun u => alphabet.all fun v => line x y z u v)
    checked0XY checked1XY checked2XY checked3XY

#print axioms checkedThree
#print axioms checkedFour
end Pivot.Scalar
