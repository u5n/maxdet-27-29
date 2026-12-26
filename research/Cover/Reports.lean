import Cover.Decks
import Cover.Reports.U000
import Cover.Reports.U001
import Cover.Reports.B001_006
import Cover.Reports.B007_010
import Cover.Reports.B011_012
import Cover.Reports.B013
import Cover.Reports.B014
import Cover.Reports.B015
import Cover.Reports.B016
import Cover.Reports.B017
import Cover.Reports.B018
import Cover.Reports.B019_021

namespace Upper29.Cover.Ends.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

noncomputable def report (rule : ShortRule) : Report deck :=
  (Report.merge (Report.merge (Report.merge (Report.merge (Report.merge (Report.merge (report000 rule) (report001 rule)) (Report.merge (report002 rule) (Report.merge (report003 rule) (report004 rule)))) (Report.merge (Report.merge (report005 rule) (report006 rule)) (Report.merge (report007 rule) (Report.merge (report008 rule) (report009 rule))))) (Report.merge (Report.merge (Report.merge (report010 rule) (report011 rule)) (Report.merge (report012 rule) (Report.merge (report013 rule) (report014 rule)))) (Report.merge (Report.merge (report015 rule) (Report.merge (report016 rule) (report017 rule))) (Report.merge (report018 rule) (Report.merge (report019 rule) (report020 rule)))))) (Report.merge (Report.merge (Report.merge (Report.merge (report021 rule) (report022 rule)) (Report.merge (report023 rule) (Report.merge (report024 rule) (report025 rule)))) (Report.merge (Report.merge (report026 rule) (report027 rule)) (Report.merge (report028 rule) (Report.merge (report029 rule) (report030 rule))))) (Report.merge (Report.merge (Report.merge (report031 rule) (report032 rule)) (Report.merge (report033 rule) (Report.merge (report034 rule) (report035 rule)))) (Report.merge (Report.merge (report036 rule) (Report.merge (report037 rule) (report038 rule))) (Report.merge (report039 rule) (Report.merge (report040 rule) (report041 rule))))))) (Report.merge (Report.merge (Report.merge (Report.merge (Report.merge (report042 rule) (report043 rule)) (Report.merge (report044 rule) (Report.merge (report045 rule) (report046 rule)))) (Report.merge (Report.merge (report047 rule) (report048 rule)) (Report.merge (report049 rule) (Report.merge (report050 rule) (report051 rule))))) (Report.merge (Report.merge (Report.merge (report052 rule) (report053 rule)) (Report.merge (report054 rule) (Report.merge (report055 rule) (report056 rule)))) (Report.merge (Report.merge (report057 rule) (Report.merge (report058 rule) (report059 rule))) (Report.merge (report060 rule) (Report.merge (report061 rule) (report062 rule)))))) (Report.merge (Report.merge (Report.merge (Report.merge (report063 rule) (report064 rule)) (Report.merge (report065 rule) (Report.merge (report066 rule) (report067 rule)))) (Report.merge (Report.merge (report068 rule) (Report.merge (report069 rule) (report070 rule))) (Report.merge (report071 rule) (Report.merge (report072 rule) (report073 rule))))) (Report.merge (Report.merge (Report.merge (report074 rule) (report075 rule)) (Report.merge (report076 rule) (Report.merge (report077 rule) (report078 rule)))) (Report.merge (Report.merge (report079 rule) (Report.merge (report080 rule) (report081 rule))) (Report.merge (report082 rule) (Report.merge (report083 rule) (report084 rule))))))))

private theorem counted {l h : ℕ} {d : Deck l h} (r : Report d) (n : ℕ) (e : r.count=n) :
    r.tasks.length = n := r.length.trans e

private theorem measured {l h : ℕ} {d : Deck l h} (r : Report d) (n : ℕ) (e : r.pairs=n) :
    assigned r.tasks = n := r.size.trans e

theorem remaining (rule : ShortRule) : (report rule).tasks.length = 0 :=
  counted (report rule) 0 rfl

theorem remaining_pairs (rule : ShortRule) : assigned (report rule).tasks = 0 :=
  measured (report rule) 0 rfl

end Upper29.Cover.Ends.Fast
