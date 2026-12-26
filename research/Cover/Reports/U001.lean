import Cover.Bind
import Cover.Decks.D002
import Cover.Preflight.V004
import Cover.Preflight.V005
import Cover.Tails.T0242
import Cover.Decks.G000
import Cover.Preflight.V006
import Cover.Preflight.V007
import Cover.Pilot.Z0314
import Cover.Tails.T0302
import Cover.Tails.T0309
import Cover.Tails.T0320
import Cover.Tails.T0351

namespace Upper29.Cover.Ends.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

noncomputable def report002 (_rule : ShortRule) : Report deck002 :=
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0192 rfl)
  (Report.merge
  (Report.skip job0193 rfl)
  (Report.skip job0194 rfl)))
  (Report.merge
  (Report.skip job0195 rfl)
  (Report.merge
  (Report.skip job0196 rfl)
  (Report.skip job0197 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job0198 rfl)
  (Report.merge
  (Report.skip job0199 rfl)
  (Report.complete (k:=200) (s:=s0200) job0200 rfl ready0200 end0200)))
  (Report.merge
  (Report.skip job0201 rfl)
  (Report.merge
  (Report.skip job0202 rfl)
  (Report.skip job0203 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0204 rfl)
  (Report.merge
  (Report.skip job0205 rfl)
  (Report.skip job0206 rfl)))
  (Report.merge
  (Report.skip job0207 rfl)
  (Report.merge
  (Report.skip job0208 rfl)
  (Report.skip job0209 rfl))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=210) (s:=s0210) job0210 rfl ready0210 end0210)
  (Report.merge
  (Report.skip job0211 rfl)
  (Report.complete (k:=212) (s:=s0212) job0212 rfl ready0212 end0212)))
  (Report.merge
  (Report.skip job0213 rfl)
  (Report.merge
  (Report.skip job0214 rfl)
  (Report.skip job0215 rfl))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=216) (s:=s0216) job0216 rfl ready0216 end0216)
  (Report.merge
  (Report.skip job0217 rfl)
  (Report.skip job0218 rfl)))
  (Report.merge
  (Report.complete (k:=219) (s:=s0219) job0219 rfl ready0219 end0219)
  (Report.merge
  (Report.skip job0220 rfl)
  (Report.skip job0221 rfl))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=222) (s:=s0222) job0222 rfl ready0222 end0222)
  (Report.merge
  (Report.skip job0223 rfl)
  (Report.skip job0224 rfl)))
  (Report.merge
  (Report.skip job0225 rfl)
  (Report.merge
  (Report.complete (k:=226) (s:=s0226) job0226 rfl ready0226 end0226)
  (Report.complete (k:=227) (s:=s0227) job0227 rfl ready0227 end0227)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0228 rfl)
  (Report.merge
  (Report.complete (k:=229) (s:=s0229) job0229 rfl ready0229 end0229)
  (Report.skip job0230 rfl)))
  (Report.merge
  (Report.skip job0231 rfl)
  (Report.merge
  (Report.skip job0232 rfl)
  (Report.skip job0233 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job0234 rfl)
  (Report.merge
  (Report.skip job0235 rfl)
  (Report.skip job0236 rfl)))
  (Report.merge
  (Report.skip job0237 rfl)
  (Report.merge
  (Report.skip job0238 rfl)
  (Report.complete (k:=239) (s:=s0239) job0239 rfl ready0239 end0239)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0240 rfl)
  (Report.merge
  (Report.skip job0241 rfl)
  (Report.done (k:=242) (s:=s0242) job0242 rfl (fun auth => Packet.bind _rule auth ready0242 (g:=core0242) (D:=vol0242) rfl rfl good0242 pass0242))))
  (Report.merge
  (Report.skip job0243 rfl)
  (Report.merge
  (Report.skip job0244 rfl)
  (Report.skip job0245 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job0246 rfl)
  (Report.merge
  (Report.complete (k:=247) (s:=s0247) job0247 rfl ready0247 end0247)
  (Report.complete (k:=248) (s:=s0248) job0248 rfl ready0248 end0248)))
  (Report.merge
  (Report.skip job0249 rfl)
  (Report.merge
  (Report.skip job0250 rfl)
  (Report.complete (k:=251) (s:=s0251) job0251 rfl ready0251 end0251)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0252 rfl)
  (Report.merge
  (Report.done (k:=253) (s:=s0253) job0253 rfl (fun auth => Packet.bind _rule auth ready0253 (g:=core0253) (D:=vol0253) rfl rfl good0253 pass0253))
  (Report.skip job0254 rfl)))
  (Report.merge
  (Report.skip job0255 rfl)
  (Report.merge
  (Report.skip job0256 rfl)
  (Report.skip job0257 rfl))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=258) (s:=s0258) job0258 rfl ready0258 end0258)
  (Report.merge
  (Report.complete (k:=259) (s:=s0259) job0259 rfl ready0259 end0259)
  (Report.skip job0260 rfl)))
  (Report.merge
  (Report.complete (k:=261) (s:=s0261) job0261 rfl ready0261 end0261)
  (Report.merge
  (Report.skip job0262 rfl)
  (Report.skip job0263 rfl))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0264 rfl)
  (Report.merge
  (Report.skip job0265 rfl)
  (Report.complete (k:=266) (s:=s0266) job0266 rfl ready0266 end0266)))
  (Report.merge
  (Report.skip job0267 rfl)
  (Report.merge
  (Report.complete (k:=268) (s:=s0268) job0268 rfl ready0268 end0268)
  (Report.skip job0269 rfl))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=270) (s:=s0270) job0270 rfl ready0270 end0270)
  (Report.merge
  (Report.complete (k:=271) (s:=s0271) job0271 rfl ready0271 end0271)
  (Report.skip job0272 rfl)))
  (Report.merge
  (Report.complete (k:=273) (s:=s0273) job0273 rfl ready0273 end0273)
  (Report.merge
  (Report.complete (k:=274) (s:=s0274) job0274 rfl ready0274 end0274)
  (Report.complete (k:=275) (s:=s0275) job0275 rfl ready0275 end0275)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0276 rfl)
  (Report.merge
  (Report.skip job0277 rfl)
  (Report.skip job0278 rfl)))
  (Report.merge
  (Report.skip job0279 rfl)
  (Report.merge
  (Report.skip job0280 rfl)
  (Report.skip job0281 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job0282 rfl)
  (Report.merge
  (Report.complete (k:=283) (s:=s0283) job0283 rfl ready0283 end0283)
  (Report.skip job0284 rfl)))
  (Report.merge
  (Report.skip job0285 rfl)
  (Report.merge
  (Report.skip job0286 rfl)
  (Report.skip job0287 rfl))))))))

end Upper29.Cover.Ends.Fast

namespace Upper29.Cover.Ends.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

noncomputable def report003 (_rule : ShortRule) : Report deck003 :=
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0288 rfl)
  (Report.merge
  (Report.skip job0289 rfl)
  (Report.skip job0290 rfl)))
  (Report.merge
  (Report.complete (k:=291) (s:=s0291) job0291 rfl ready0291 end0291)
  (Report.merge
  (Report.complete (k:=292) (s:=s0292) job0292 rfl ready0292 end0292)
  (Report.skip job0293 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job0294 rfl)
  (Report.merge
  (Report.skip job0295 rfl)
  (Report.skip job0296 rfl)))
  (Report.merge
  (Report.skip job0297 rfl)
  (Report.merge
  (Report.skip job0298 rfl)
  (Report.skip job0299 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0300 rfl)
  (Report.merge
  (Report.skip job0301 rfl)
  (Report.done (k:=302) (s:=s0302) job0302 rfl (fun auth => Packet.bind _rule auth ready0302 (g:=core0302) (D:=vol0302) rfl rfl good0302 pass0302))))
  (Report.merge
  (Report.skip job0303 rfl)
  (Report.merge
  (Report.complete (k:=304) (s:=s0304) job0304 rfl ready0304 end0304)
  (Report.complete (k:=305) (s:=s0305) job0305 rfl ready0305 end0305))))
  (Report.merge
  (Report.merge
  (Report.skip job0306 rfl)
  (Report.merge
  (Report.skip job0307 rfl)
  (Report.skip job0308 rfl)))
  (Report.merge
  (Report.done (k:=309) (s:=s0309) job0309 rfl (fun auth => Packet.bind _rule auth ready0309 (g:=core0309) (D:=vol0309) rfl rfl good0309 pass0309))
  (Report.merge
  (Report.complete (k:=310) (s:=s0310) job0310 rfl ready0310 end0310)
  (Report.complete (k:=311) (s:=s0311) job0311 rfl ready0311 end0311))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=312) (s:=s0312) job0312 rfl ready0312 end0312)
  (Report.merge
  (Report.complete (k:=313) (s:=s0313) job0313 rfl ready0313 end0313)
  (Report.complete (k:=314) (s:=s0314) job0314 rfl ready0314 end0314)))
  (Report.merge
  (Report.skip job0315 rfl)
  (Report.merge
  (Report.complete (k:=316) (s:=s0316) job0316 rfl ready0316 end0316)
  (Report.complete (k:=317) (s:=s0317) job0317 rfl ready0317 end0317))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=318) (s:=s0318) job0318 rfl ready0318 end0318)
  (Report.merge
  (Report.complete (k:=319) (s:=s0319) job0319 rfl ready0319 end0319)
  (Report.done (k:=320) (s:=s0320) job0320 rfl (fun auth => Packet.bind _rule auth ready0320 (g:=core0320) (D:=vol0320) rfl rfl good0320 pass0320))))
  (Report.merge
  (Report.skip job0321 rfl)
  (Report.merge
  (Report.skip job0322 rfl)
  (Report.complete (k:=323) (s:=s0323) job0323 rfl ready0323 end0323)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=324) (s:=s0324) job0324 rfl ready0324 end0324)
  (Report.merge
  (Report.skip job0325 rfl)
  (Report.skip job0326 rfl)))
  (Report.merge
  (Report.skip job0327 rfl)
  (Report.merge
  (Report.skip job0328 rfl)
  (Report.complete (k:=329) (s:=s0329) job0329 rfl ready0329 end0329))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=330) (s:=s0330) job0330 rfl ready0330 end0330)
  (Report.merge
  (Report.skip job0331 rfl)
  (Report.skip job0332 rfl)))
  (Report.merge
  (Report.skip job0333 rfl)
  (Report.merge
  (Report.complete (k:=334) (s:=s0334) job0334 rfl ready0334 end0334)
  (Report.skip job0335 rfl)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=336) (s:=s0336) job0336 rfl ready0336 end0336)
  (Report.merge
  (Report.skip job0337 rfl)
  (Report.skip job0338 rfl)))
  (Report.merge
  (Report.skip job0339 rfl)
  (Report.merge
  (Report.complete (k:=340) (s:=s0340) job0340 rfl ready0340 end0340)
  (Report.complete (k:=341) (s:=s0341) job0341 rfl ready0341 end0341))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=342) (s:=s0342) job0342 rfl ready0342 end0342)
  (Report.merge
  (Report.complete (k:=343) (s:=s0343) job0343 rfl ready0343 end0343)
  (Report.skip job0344 rfl)))
  (Report.merge
  (Report.complete (k:=345) (s:=s0345) job0345 rfl ready0345 end0345)
  (Report.merge
  (Report.complete (k:=346) (s:=s0346) job0346 rfl ready0346 end0346)
  (Report.complete (k:=347) (s:=s0347) job0347 rfl ready0347 end0347)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=348) (s:=s0348) job0348 rfl ready0348 end0348)
  (Report.merge
  (Report.skip job0349 rfl)
  (Report.skip job0350 rfl)))
  (Report.merge
  (Report.done (k:=351) (s:=s0351) job0351 rfl (fun auth => Packet.bind _rule auth ready0351 (g:=core0351) (D:=vol0351) rfl rfl good0351 pass0351))
  (Report.merge
  (Report.complete (k:=352) (s:=s0352) job0352 rfl ready0352 end0352)
  (Report.skip job0353 rfl))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=354) (s:=s0354) job0354 rfl ready0354 end0354)
  (Report.merge
  (Report.complete (k:=355) (s:=s0355) job0355 rfl ready0355 end0355)
  (Report.complete (k:=356) (s:=s0356) job0356 rfl ready0356 end0356)))
  (Report.merge
  (Report.complete (k:=357) (s:=s0357) job0357 rfl ready0357 end0357)
  (Report.merge
  (Report.complete (k:=358) (s:=s0358) job0358 rfl ready0358 end0358)
  (Report.skip job0359 rfl))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job0360 rfl)
  (Report.merge
  (Report.complete (k:=361) (s:=s0361) job0361 rfl ready0361 end0361)
  (Report.complete (k:=362) (s:=s0362) job0362 rfl ready0362 end0362)))
  (Report.merge
  (Report.complete (k:=363) (s:=s0363) job0363 rfl ready0363 end0363)
  (Report.merge
  (Report.skip job0364 rfl)
  (Report.skip job0365 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job0366 rfl)
  (Report.merge
  (Report.complete (k:=367) (s:=s0367) job0367 rfl ready0367 end0367)
  (Report.complete (k:=368) (s:=s0368) job0368 rfl ready0368 end0368)))
  (Report.merge
  (Report.complete (k:=369) (s:=s0369) job0369 rfl ready0369 end0369)
  (Report.merge
  (Report.complete (k:=370) (s:=s0370) job0370 rfl ready0370 end0370)
  (Report.complete (k:=371) (s:=s0371) job0371 rfl ready0371 end0371)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=372) (s:=s0372) job0372 rfl ready0372 end0372)
  (Report.merge
  (Report.complete (k:=373) (s:=s0373) job0373 rfl ready0373 end0373)
  (Report.complete (k:=374) (s:=s0374) job0374 rfl ready0374 end0374)))
  (Report.merge
  (Report.skip job0375 rfl)
  (Report.merge
  (Report.complete (k:=376) (s:=s0376) job0376 rfl ready0376 end0376)
  (Report.complete (k:=377) (s:=s0377) job0377 rfl ready0377 end0377))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=378) (s:=s0378) job0378 rfl ready0378 end0378)
  (Report.merge
  (Report.complete (k:=379) (s:=s0379) job0379 rfl ready0379 end0379)
  (Report.complete (k:=380) (s:=s0380) job0380 rfl ready0380 end0380)))
  (Report.merge
  (Report.skip job0381 rfl)
  (Report.merge
  (Report.complete (k:=382) (s:=s0382) job0382 rfl ready0382 end0382)
  (Report.skip job0383 rfl))))))))

end Upper29.Cover.Ends.Fast
