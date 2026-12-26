import Cover.Frames01
import Cover.Frames02

namespace Upper29.Cover
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000

def page_1_0 : Page := ⟨29,29,823,[⟨9223372036854775809,1,29,1,false⟩],[]⟩
def steps_1_0 : List Edge := [⟨[(0, -1)],32,n2_0⟩,⟨[],32,n2_1⟩]
theorem ok_1_0 : page_1_0.checked steps_1_0 n1_0 1 1413619977841376753822343762242622088806400 = true := by decide +kernel

end Upper29.Cover
