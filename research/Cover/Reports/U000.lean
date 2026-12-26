import Cover.Bind
import Cover.Decks.D000
import Cover.Preflight.V000
import Cover.Preflight.V001
import Cover.Pilot.Z0005
import Cover.Pilot.Z0021
import Cover.Tails.T0045
import Cover.Tails.T0047
import Cover.Tails.T0059
import Cover.Decks.D001
import Cover.Preflight.V002
import Cover.Preflight.V003

namespace Upper29.Cover.Ends.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

noncomputable def report000 (_rule : ShortRule) : Report deck000 :=
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0000 rfl)
  (Report.merge
  (Report.skip job0001 rfl)
  (Report.skip job0002 rfl)))
  (Report.merge
  (Report.skip job0003 rfl)
  (Report.merge
  (Report.skip job0004 rfl)
  (Report.complete (k:=5) (s:=s0005) job0005 rfl ready0005 end0005))))
  (Report.merge
  (Report.merge
  (Report.skip job0006 rfl)
  (Report.merge
  (Report.complete (k:=7) (s:=s0007) job0007 rfl ready0007 end0007)
  (Report.skip job0008 rfl)))
  (Report.merge
  (Report.skip job0009 rfl)
  (Report.merge
  (Report.skip job0010 rfl)
  (Report.skip job0011 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0012 rfl)
  (Report.merge
  (Report.skip job0013 rfl)
  (Report.skip job0014 rfl)))
  (Report.merge
  (Report.skip job0015 rfl)
  (Report.merge
  (Report.skip job0016 rfl)
  (Report.skip job0017 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job0018 rfl)
  (Report.merge
  (Report.skip job0019 rfl)
  (Report.skip job0020 rfl)))
  (Report.merge
  (Report.complete (k:=21) (s:=s0021) job0021 rfl ready0021 end0021)
  (Report.merge
  (Report.skip job0022 rfl)
  (Report.skip job0023 rfl))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0024 rfl)
  (Report.merge
  (Report.skip job0025 rfl)
  (Report.complete (k:=26) (s:=s0026) job0026 rfl ready0026 end0026)))
  (Report.merge
  (Report.skip job0027 rfl)
  (Report.merge
  (Report.complete (k:=28) (s:=s0028) job0028 rfl ready0028 end0028)
  (Report.complete (k:=29) (s:=s0029) job0029 rfl ready0029 end0029))))
  (Report.merge
  (Report.merge
  (Report.skip job0030 rfl)
  (Report.merge
  (Report.skip job0031 rfl)
  (Report.skip job0032 rfl)))
  (Report.merge
  (Report.skip job0033 rfl)
  (Report.merge
  (Report.skip job0034 rfl)
  (Report.skip job0035 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=36) (s:=s0036) job0036 rfl ready0036 end0036)
  (Report.merge
  (Report.complete (k:=37) (s:=s0037) job0037 rfl ready0037 end0037)
  (Report.complete (k:=38) (s:=s0038) job0038 rfl ready0038 end0038)))
  (Report.merge
  (Report.skip job0039 rfl)
  (Report.merge
  (Report.complete (k:=40) (s:=s0040) job0040 rfl ready0040 end0040)
  (Report.skip job0041 rfl))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=42) (s:=s0042) job0042 rfl ready0042 end0042)
  (Report.merge
  (Report.skip job0043 rfl)
  (Report.skip job0044 rfl)))
  (Report.merge
  (Report.done (k:=45) (s:=s0045) job0045 rfl (fun auth => Packet.bind _rule auth ready0045 (g:=core0045) (D:=vol0045) rfl rfl good0045 pass0045))
  (Report.merge
  (Report.complete (k:=46) (s:=s0046) job0046 rfl ready0046 end0046)
  (Report.done (k:=47) (s:=s0047) job0047 rfl (fun auth => Packet.bind _rule auth ready0047 (g:=core0047) (D:=vol0047) rfl rfl good0047 pass0047))))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0048 rfl)
  (Report.merge
  (Report.skip job0049 rfl)
  (Report.skip job0050 rfl)))
  (Report.merge
  (Report.skip job0051 rfl)
  (Report.merge
  (Report.skip job0052 rfl)
  (Report.complete (k:=53) (s:=s0053) job0053 rfl ready0053 end0053))))
  (Report.merge
  (Report.merge
  (Report.skip job0054 rfl)
  (Report.merge
  (Report.skip job0055 rfl)
  (Report.skip job0056 rfl)))
  (Report.merge
  (Report.skip job0057 rfl)
  (Report.merge
  (Report.complete (k:=58) (s:=s0058) job0058 rfl ready0058 end0058)
  (Report.done (k:=59) (s:=s0059) job0059 rfl (fun auth => Packet.bind _rule auth ready0059 (g:=core0059) (D:=vol0059) rfl rfl good0059 pass0059))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0060 rfl)
  (Report.merge
  (Report.skip job0061 rfl)
  (Report.skip job0062 rfl)))
  (Report.merge
  (Report.skip job0063 rfl)
  (Report.merge
  (Report.skip job0064 rfl)
  (Report.skip job0065 rfl))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=66) (s:=s0066) job0066 rfl ready0066 end0066)
  (Report.merge
  (Report.skip job0067 rfl)
  (Report.skip job0068 rfl)))
  (Report.merge
  (Report.skip job0069 rfl)
  (Report.merge
  (Report.skip job0070 rfl)
  (Report.skip job0071 rfl))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0072 rfl)
  (Report.merge
  (Report.complete (k:=73) (s:=s0073) job0073 rfl ready0073 end0073)
  (Report.skip job0074 rfl)))
  (Report.merge
  (Report.skip job0075 rfl)
  (Report.merge
  (Report.skip job0076 rfl)
  (Report.skip job0077 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job0078 rfl)
  (Report.merge
  (Report.skip job0079 rfl)
  (Report.skip job0080 rfl)))
  (Report.merge
  (Report.skip job0081 rfl)
  (Report.merge
  (Report.skip job0082 rfl)
  (Report.skip job0083 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0084 rfl)
  (Report.merge
  (Report.skip job0085 rfl)
  (Report.skip job0086 rfl)))
  (Report.merge
  (Report.skip job0087 rfl)
  (Report.merge
  (Report.skip job0088 rfl)
  (Report.skip job0089 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job0090 rfl)
  (Report.merge
  (Report.skip job0091 rfl)
  (Report.skip job0092 rfl)))
  (Report.merge
  (Report.skip job0093 rfl)
  (Report.merge
  (Report.skip job0094 rfl)
  (Report.complete (k:=95) (s:=s0095) job0095 rfl ready0095 end0095))))))))

end Upper29.Cover.Ends.Fast

namespace Upper29.Cover.Ends.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

noncomputable def report001 (_rule : ShortRule) : Report deck001 :=
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=96) (s:=s0096) job0096 rfl ready0096 end0096)
  (Report.merge
  (Report.skip job0097 rfl)
  (Report.skip job0098 rfl)))
  (Report.merge
  (Report.skip job0099 rfl)
  (Report.merge
  (Report.skip job0100 rfl)
  (Report.skip job0101 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job0102 rfl)
  (Report.merge
  (Report.skip job0103 rfl)
  (Report.skip job0104 rfl)))
  (Report.merge
  (Report.skip job0105 rfl)
  (Report.merge
  (Report.skip job0106 rfl)
  (Report.skip job0107 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0108 rfl)
  (Report.merge
  (Report.skip job0109 rfl)
  (Report.skip job0110 rfl)))
  (Report.merge
  (Report.complete (k:=111) (s:=s0111) job0111 rfl ready0111 end0111)
  (Report.merge
  (Report.complete (k:=112) (s:=s0112) job0112 rfl ready0112 end0112)
  (Report.skip job0113 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job0114 rfl)
  (Report.merge
  (Report.skip job0115 rfl)
  (Report.skip job0116 rfl)))
  (Report.merge
  (Report.skip job0117 rfl)
  (Report.merge
  (Report.skip job0118 rfl)
  (Report.skip job0119 rfl))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0120 rfl)
  (Report.merge
  (Report.skip job0121 rfl)
  (Report.skip job0122 rfl)))
  (Report.merge
  (Report.skip job0123 rfl)
  (Report.merge
  (Report.complete (k:=124) (s:=s0124) job0124 rfl ready0124 end0124)
  (Report.skip job0125 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job0126 rfl)
  (Report.merge
  (Report.skip job0127 rfl)
  (Report.complete (k:=128) (s:=s0128) job0128 rfl ready0128 end0128)))
  (Report.merge
  (Report.complete (k:=129) (s:=s0129) job0129 rfl ready0129 end0129)
  (Report.merge
  (Report.skip job0130 rfl)
  (Report.skip job0131 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0132 rfl)
  (Report.merge
  (Report.skip job0133 rfl)
  (Report.skip job0134 rfl)))
  (Report.merge
  (Report.skip job0135 rfl)
  (Report.merge
  (Report.skip job0136 rfl)
  (Report.skip job0137 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job0138 rfl)
  (Report.merge
  (Report.complete (k:=139) (s:=s0139) job0139 rfl ready0139 end0139)
  (Report.skip job0140 rfl)))
  (Report.merge
  (Report.skip job0141 rfl)
  (Report.merge
  (Report.skip job0142 rfl)
  (Report.skip job0143 rfl)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0144 rfl)
  (Report.merge
  (Report.skip job0145 rfl)
  (Report.skip job0146 rfl)))
  (Report.merge
  (Report.skip job0147 rfl)
  (Report.merge
  (Report.skip job0148 rfl)
  (Report.skip job0149 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job0150 rfl)
  (Report.merge
  (Report.skip job0151 rfl)
  (Report.skip job0152 rfl)))
  (Report.merge
  (Report.skip job0153 rfl)
  (Report.merge
  (Report.complete (k:=154) (s:=s0154) job0154 rfl ready0154 end0154)
  (Report.skip job0155 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0156 rfl)
  (Report.merge
  (Report.skip job0157 rfl)
  (Report.complete (k:=158) (s:=s0158) job0158 rfl ready0158 end0158)))
  (Report.merge
  (Report.skip job0159 rfl)
  (Report.merge
  (Report.skip job0160 rfl)
  (Report.skip job0161 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job0162 rfl)
  (Report.merge
  (Report.skip job0163 rfl)
  (Report.skip job0164 rfl)))
  (Report.merge
  (Report.skip job0165 rfl)
  (Report.merge
  (Report.complete (k:=166) (s:=s0166) job0166 rfl ready0166 end0166)
  (Report.skip job0167 rfl))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0168 rfl)
  (Report.merge
  (Report.skip job0169 rfl)
  (Report.skip job0170 rfl)))
  (Report.merge
  (Report.complete (k:=171) (s:=s0171) job0171 rfl ready0171 end0171)
  (Report.merge
  (Report.skip job0172 rfl)
  (Report.complete (k:=173) (s:=s0173) job0173 rfl ready0173 end0173))))
  (Report.merge
  (Report.merge
  (Report.skip job0174 rfl)
  (Report.merge
  (Report.skip job0175 rfl)
  (Report.skip job0176 rfl)))
  (Report.merge
  (Report.skip job0177 rfl)
  (Report.merge
  (Report.skip job0178 rfl)
  (Report.skip job0179 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0180 rfl)
  (Report.merge
  (Report.skip job0181 rfl)
  (Report.skip job0182 rfl)))
  (Report.merge
  (Report.skip job0183 rfl)
  (Report.merge
  (Report.skip job0184 rfl)
  (Report.skip job0185 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job0186 rfl)
  (Report.merge
  (Report.skip job0187 rfl)
  (Report.complete (k:=188) (s:=s0188) job0188 rfl ready0188 end0188)))
  (Report.merge
  (Report.skip job0189 rfl)
  (Report.merge
  (Report.skip job0190 rfl)
  (Report.skip job0191 rfl))))))))

end Upper29.Cover.Ends.Fast
