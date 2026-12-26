import Cover.Bind
import Cover.Decks.G019
import Cover.Preflight.V152
import Cover.Preflight.V153
import Cover.Tails.T7297
import Cover.Tails.T7340
import Cover.Tails.T7344
import Cover.Preflight.V154
import Cover.Preflight.V155
import Cover.Tails.T7452
import Cover.Preflight.V156
import Cover.Preflight.V157
import Cover.Tails.T7512
import Cover.Preflight.V158
import Cover.Preflight.V159
import Cover.Tails.T7588
import Cover.Tails.T7604
import Cover.Tails.T7668
import Cover.Decks.G020
import Cover.Preflight.V160
import Cover.Preflight.V161
import Cover.Tails.T7681
import Cover.Decks.D081
import Cover.Preflight.V162
import Cover.Preflight.V163
import Cover.Tails.T7790
import Cover.Tails.T7842
import Cover.Decks.D082
import Cover.Preflight.V164
import Cover.Preflight.V165
import Cover.Decks.D083
import Cover.Preflight.V166
import Cover.Preflight.V167
import Cover.Decks.D084
import Cover.Preflight.V168

namespace Upper29.Cover.Ends.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

noncomputable def report076 (_rule : ShortRule) : Report deck076 :=
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job7296 rfl)
  (Report.merge
  (Report.done (k:=7297) (s:=s7297) job7297 rfl (fun auth => Packet.bind _rule auth ready7297 (g:=core7297) (D:=vol7297) rfl rfl good7297 pass7297))
  (Report.done (k:=7298) (s:=s7298) job7298 rfl (fun auth => Packet.bind _rule auth ready7298 (g:=core7298) (D:=vol7298) rfl rfl good7298 pass7298))))
  (Report.merge
  (Report.done (k:=7299) (s:=s7299) job7299 rfl (fun auth => Packet.bind _rule auth ready7299 (g:=core7299) (D:=vol7299) rfl rfl good7299 pass7299))
  (Report.merge
  (Report.done (k:=7300) (s:=s7300) job7300 rfl (fun auth => Packet.bind _rule auth ready7300 (g:=core7300) (D:=vol7300) rfl rfl good7300 pass7300))
  (Report.done (k:=7301) (s:=s7301) job7301 rfl (fun auth => Packet.bind _rule auth ready7301 (g:=core7301) (D:=vol7301) rfl rfl good7301 pass7301)))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7302) (s:=s7302) job7302 rfl ready7302 end7302)
  (Report.merge
  (Report.complete (k:=7303) (s:=s7303) job7303 rfl ready7303 end7303)
  (Report.done (k:=7304) (s:=s7304) job7304 rfl (fun auth => Packet.bind _rule auth ready7304 (g:=core7304) (D:=vol7304) rfl rfl good7304 pass7304))))
  (Report.merge
  (Report.done (k:=7305) (s:=s7305) job7305 rfl (fun auth => Packet.bind _rule auth ready7305 (g:=core7305) (D:=vol7305) rfl rfl good7305 pass7305))
  (Report.merge
  (Report.complete (k:=7306) (s:=s7306) job7306 rfl ready7306 end7306)
  (Report.complete (k:=7307) (s:=s7307) job7307 rfl ready7307 end7307)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7308) (s:=s7308) job7308 rfl ready7308 end7308)
  (Report.merge
  (Report.complete (k:=7309) (s:=s7309) job7309 rfl ready7309 end7309)
  (Report.complete (k:=7310) (s:=s7310) job7310 rfl ready7310 end7310)))
  (Report.merge
  (Report.done (k:=7311) (s:=s7311) job7311 rfl (fun auth => Packet.bind _rule auth ready7311 (g:=core7311) (D:=vol7311) rfl rfl good7311 pass7311))
  (Report.merge
  (Report.done (k:=7312) (s:=s7312) job7312 rfl (fun auth => Packet.bind _rule auth ready7312 (g:=core7312) (D:=vol7312) rfl rfl good7312 pass7312))
  (Report.complete (k:=7313) (s:=s7313) job7313 rfl ready7313 end7313))))
  (Report.merge
  (Report.merge
  (Report.skip job7314 rfl)
  (Report.merge
  (Report.skip job7315 rfl)
  (Report.complete (k:=7316) (s:=s7316) job7316 rfl ready7316 end7316)))
  (Report.merge
  (Report.complete (k:=7317) (s:=s7317) job7317 rfl ready7317 end7317)
  (Report.merge
  (Report.complete (k:=7318) (s:=s7318) job7318 rfl ready7318 end7318)
  (Report.complete (k:=7319) (s:=s7319) job7319 rfl ready7319 end7319))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7320) (s:=s7320) job7320 rfl ready7320 end7320)
  (Report.merge
  (Report.complete (k:=7321) (s:=s7321) job7321 rfl ready7321 end7321)
  (Report.complete (k:=7322) (s:=s7322) job7322 rfl ready7322 end7322)))
  (Report.merge
  (Report.done (k:=7323) (s:=s7323) job7323 rfl (fun auth => Packet.bind _rule auth ready7323 (g:=core7323) (D:=vol7323) rfl rfl good7323 pass7323))
  (Report.merge
  (Report.done (k:=7324) (s:=s7324) job7324 rfl (fun auth => Packet.bind _rule auth ready7324 (g:=core7324) (D:=vol7324) rfl rfl good7324 pass7324))
  (Report.done (k:=7325) (s:=s7325) job7325 rfl (fun auth => Packet.bind _rule auth ready7325 (g:=core7325) (D:=vol7325) rfl rfl good7325 pass7325)))))
  (Report.merge
  (Report.merge
  (Report.done (k:=7326) (s:=s7326) job7326 rfl (fun auth => Packet.bind _rule auth ready7326 (g:=core7326) (D:=vol7326) rfl rfl good7326 pass7326))
  (Report.merge
  (Report.done (k:=7327) (s:=s7327) job7327 rfl (fun auth => Packet.bind _rule auth ready7327 (g:=core7327) (D:=vol7327) rfl rfl good7327 pass7327))
  (Report.complete (k:=7328) (s:=s7328) job7328 rfl ready7328 end7328)))
  (Report.merge
  (Report.complete (k:=7329) (s:=s7329) job7329 rfl ready7329 end7329)
  (Report.merge
  (Report.complete (k:=7330) (s:=s7330) job7330 rfl ready7330 end7330)
  (Report.complete (k:=7331) (s:=s7331) job7331 rfl ready7331 end7331)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7332) (s:=s7332) job7332 rfl ready7332 end7332)
  (Report.merge
  (Report.skip job7333 rfl)
  (Report.complete (k:=7334) (s:=s7334) job7334 rfl ready7334 end7334)))
  (Report.merge
  (Report.complete (k:=7335) (s:=s7335) job7335 rfl ready7335 end7335)
  (Report.merge
  (Report.complete (k:=7336) (s:=s7336) job7336 rfl ready7336 end7336)
  (Report.complete (k:=7337) (s:=s7337) job7337 rfl ready7337 end7337))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7338) (s:=s7338) job7338 rfl ready7338 end7338)
  (Report.merge
  (Report.done (k:=7339) (s:=s7339) job7339 rfl (fun auth => Packet.bind _rule auth ready7339 (g:=core7339) (D:=vol7339) rfl rfl good7339 pass7339))
  (Report.done (k:=7340) (s:=s7340) job7340 rfl (fun auth => Packet.bind _rule auth ready7340 (g:=core7340) (D:=vol7340) rfl rfl good7340 pass7340))))
  (Report.merge
  (Report.complete (k:=7341) (s:=s7341) job7341 rfl ready7341 end7341)
  (Report.merge
  (Report.complete (k:=7342) (s:=s7342) job7342 rfl ready7342 end7342)
  (Report.complete (k:=7343) (s:=s7343) job7343 rfl ready7343 end7343)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=7344) (s:=s7344) job7344 rfl (fun auth => Packet.bind _rule auth ready7344 (g:=core7344) (D:=vol7344) rfl rfl good7344 pass7344))
  (Report.merge
  (Report.skip job7345 rfl)
  (Report.complete (k:=7346) (s:=s7346) job7346 rfl ready7346 end7346)))
  (Report.merge
  (Report.complete (k:=7347) (s:=s7347) job7347 rfl ready7347 end7347)
  (Report.merge
  (Report.skip job7348 rfl)
  (Report.skip job7349 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job7350 rfl)
  (Report.merge
  (Report.complete (k:=7351) (s:=s7351) job7351 rfl ready7351 end7351)
  (Report.complete (k:=7352) (s:=s7352) job7352 rfl ready7352 end7352)))
  (Report.merge
  (Report.complete (k:=7353) (s:=s7353) job7353 rfl ready7353 end7353)
  (Report.merge
  (Report.complete (k:=7354) (s:=s7354) job7354 rfl ready7354 end7354)
  (Report.complete (k:=7355) (s:=s7355) job7355 rfl ready7355 end7355)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7356) (s:=s7356) job7356 rfl ready7356 end7356)
  (Report.merge
  (Report.skip job7357 rfl)
  (Report.skip job7358 rfl)))
  (Report.merge
  (Report.complete (k:=7359) (s:=s7359) job7359 rfl ready7359 end7359)
  (Report.merge
  (Report.complete (k:=7360) (s:=s7360) job7360 rfl ready7360 end7360)
  (Report.complete (k:=7361) (s:=s7361) job7361 rfl ready7361 end7361))))
  (Report.merge
  (Report.merge
  (Report.skip job7362 rfl)
  (Report.merge
  (Report.complete (k:=7363) (s:=s7363) job7363 rfl ready7363 end7363)
  (Report.complete (k:=7364) (s:=s7364) job7364 rfl ready7364 end7364)))
  (Report.merge
  (Report.complete (k:=7365) (s:=s7365) job7365 rfl ready7365 end7365)
  (Report.merge
  (Report.complete (k:=7366) (s:=s7366) job7366 rfl ready7366 end7366)
  (Report.complete (k:=7367) (s:=s7367) job7367 rfl ready7367 end7367))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7368) (s:=s7368) job7368 rfl ready7368 end7368)
  (Report.merge
  (Report.skip job7369 rfl)
  (Report.complete (k:=7370) (s:=s7370) job7370 rfl ready7370 end7370)))
  (Report.merge
  (Report.complete (k:=7371) (s:=s7371) job7371 rfl ready7371 end7371)
  (Report.merge
  (Report.skip job7372 rfl)
  (Report.complete (k:=7373) (s:=s7373) job7373 rfl ready7373 end7373))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7374) (s:=s7374) job7374 rfl ready7374 end7374)
  (Report.merge
  (Report.skip job7375 rfl)
  (Report.skip job7376 rfl)))
  (Report.merge
  (Report.complete (k:=7377) (s:=s7377) job7377 rfl ready7377 end7377)
  (Report.merge
  (Report.complete (k:=7378) (s:=s7378) job7378 rfl ready7378 end7378)
  (Report.complete (k:=7379) (s:=s7379) job7379 rfl ready7379 end7379)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=7380) (s:=s7380) job7380 rfl (fun auth => Packet.bind _rule auth ready7380 (g:=core7380) (D:=vol7380) rfl rfl good7380 pass7380))
  (Report.merge
  (Report.complete (k:=7381) (s:=s7381) job7381 rfl ready7381 end7381)
  (Report.complete (k:=7382) (s:=s7382) job7382 rfl ready7382 end7382)))
  (Report.merge
  (Report.complete (k:=7383) (s:=s7383) job7383 rfl ready7383 end7383)
  (Report.merge
  (Report.complete (k:=7384) (s:=s7384) job7384 rfl ready7384 end7384)
  (Report.skip job7385 rfl))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7386) (s:=s7386) job7386 rfl ready7386 end7386)
  (Report.merge
  (Report.done (k:=7387) (s:=s7387) job7387 rfl (fun auth => Packet.bind _rule auth ready7387 (g:=core7387) (D:=vol7387) rfl rfl good7387 pass7387))
  (Report.skip job7388 rfl)))
  (Report.merge
  (Report.done (k:=7389) (s:=s7389) job7389 rfl (fun auth => Packet.bind _rule auth ready7389 (g:=core7389) (D:=vol7389) rfl rfl good7389 pass7389))
  (Report.merge
  (Report.complete (k:=7390) (s:=s7390) job7390 rfl ready7390 end7390)
  (Report.skip job7391 rfl))))))))

end Upper29.Cover.Ends.Fast

namespace Upper29.Cover.Ends.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

noncomputable def report077 (_rule : ShortRule) : Report deck077 :=
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7392) (s:=s7392) job7392 rfl ready7392 end7392)
  (Report.merge
  (Report.complete (k:=7393) (s:=s7393) job7393 rfl ready7393 end7393)
  (Report.skip job7394 rfl)))
  (Report.merge
  (Report.skip job7395 rfl)
  (Report.merge
  (Report.complete (k:=7396) (s:=s7396) job7396 rfl ready7396 end7396)
  (Report.skip job7397 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job7398 rfl)
  (Report.merge
  (Report.skip job7399 rfl)
  (Report.skip job7400 rfl)))
  (Report.merge
  (Report.complete (k:=7401) (s:=s7401) job7401 rfl ready7401 end7401)
  (Report.merge
  (Report.skip job7402 rfl)
  (Report.skip job7403 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7404) (s:=s7404) job7404 rfl ready7404 end7404)
  (Report.merge
  (Report.skip job7405 rfl)
  (Report.skip job7406 rfl)))
  (Report.merge
  (Report.complete (k:=7407) (s:=s7407) job7407 rfl ready7407 end7407)
  (Report.merge
  (Report.skip job7408 rfl)
  (Report.complete (k:=7409) (s:=s7409) job7409 rfl ready7409 end7409))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7410) (s:=s7410) job7410 rfl ready7410 end7410)
  (Report.merge
  (Report.complete (k:=7411) (s:=s7411) job7411 rfl ready7411 end7411)
  (Report.complete (k:=7412) (s:=s7412) job7412 rfl ready7412 end7412)))
  (Report.merge
  (Report.complete (k:=7413) (s:=s7413) job7413 rfl ready7413 end7413)
  (Report.merge
  (Report.complete (k:=7414) (s:=s7414) job7414 rfl ready7414 end7414)
  (Report.skip job7415 rfl))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job7416 rfl)
  (Report.merge
  (Report.complete (k:=7417) (s:=s7417) job7417 rfl ready7417 end7417)
  (Report.complete (k:=7418) (s:=s7418) job7418 rfl ready7418 end7418)))
  (Report.merge
  (Report.complete (k:=7419) (s:=s7419) job7419 rfl ready7419 end7419)
  (Report.merge
  (Report.complete (k:=7420) (s:=s7420) job7420 rfl ready7420 end7420)
  (Report.complete (k:=7421) (s:=s7421) job7421 rfl ready7421 end7421))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7422) (s:=s7422) job7422 rfl ready7422 end7422)
  (Report.merge
  (Report.complete (k:=7423) (s:=s7423) job7423 rfl ready7423 end7423)
  (Report.complete (k:=7424) (s:=s7424) job7424 rfl ready7424 end7424)))
  (Report.merge
  (Report.skip job7425 rfl)
  (Report.merge
  (Report.complete (k:=7426) (s:=s7426) job7426 rfl ready7426 end7426)
  (Report.complete (k:=7427) (s:=s7427) job7427 rfl ready7427 end7427)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7428) (s:=s7428) job7428 rfl ready7428 end7428)
  (Report.merge
  (Report.skip job7429 rfl)
  (Report.skip job7430 rfl)))
  (Report.merge
  (Report.complete (k:=7431) (s:=s7431) job7431 rfl ready7431 end7431)
  (Report.merge
  (Report.skip job7432 rfl)
  (Report.complete (k:=7433) (s:=s7433) job7433 rfl ready7433 end7433))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7434) (s:=s7434) job7434 rfl ready7434 end7434)
  (Report.merge
  (Report.complete (k:=7435) (s:=s7435) job7435 rfl ready7435 end7435)
  (Report.complete (k:=7436) (s:=s7436) job7436 rfl ready7436 end7436)))
  (Report.merge
  (Report.complete (k:=7437) (s:=s7437) job7437 rfl ready7437 end7437)
  (Report.merge
  (Report.skip job7438 rfl)
  (Report.complete (k:=7439) (s:=s7439) job7439 rfl ready7439 end7439)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7440) (s:=s7440) job7440 rfl ready7440 end7440)
  (Report.merge
  (Report.complete (k:=7441) (s:=s7441) job7441 rfl ready7441 end7441)
  (Report.complete (k:=7442) (s:=s7442) job7442 rfl ready7442 end7442)))
  (Report.merge
  (Report.complete (k:=7443) (s:=s7443) job7443 rfl ready7443 end7443)
  (Report.merge
  (Report.complete (k:=7444) (s:=s7444) job7444 rfl ready7444 end7444)
  (Report.complete (k:=7445) (s:=s7445) job7445 rfl ready7445 end7445))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7446) (s:=s7446) job7446 rfl ready7446 end7446)
  (Report.merge
  (Report.skip job7447 rfl)
  (Report.complete (k:=7448) (s:=s7448) job7448 rfl ready7448 end7448)))
  (Report.merge
  (Report.skip job7449 rfl)
  (Report.merge
  (Report.complete (k:=7450) (s:=s7450) job7450 rfl ready7450 end7450)
  (Report.complete (k:=7451) (s:=s7451) job7451 rfl ready7451 end7451)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=7452) (s:=s7452) job7452 rfl (fun auth => Packet.bind _rule auth ready7452 (g:=core7452) (D:=vol7452) rfl rfl good7452 pass7452))
  (Report.merge
  (Report.done (k:=7453) (s:=s7453) job7453 rfl (fun auth => Packet.bind _rule auth ready7453 (g:=core7453) (D:=vol7453) rfl rfl good7453 pass7453))
  (Report.complete (k:=7454) (s:=s7454) job7454 rfl ready7454 end7454)))
  (Report.merge
  (Report.done (k:=7455) (s:=s7455) job7455 rfl (fun auth => Packet.bind _rule auth ready7455 (g:=core7455) (D:=vol7455) rfl rfl good7455 pass7455))
  (Report.merge
  (Report.complete (k:=7456) (s:=s7456) job7456 rfl ready7456 end7456)
  (Report.complete (k:=7457) (s:=s7457) job7457 rfl ready7457 end7457))))
  (Report.merge
  (Report.merge
  (Report.skip job7458 rfl)
  (Report.merge
  (Report.complete (k:=7459) (s:=s7459) job7459 rfl ready7459 end7459)
  (Report.complete (k:=7460) (s:=s7460) job7460 rfl ready7460 end7460)))
  (Report.merge
  (Report.complete (k:=7461) (s:=s7461) job7461 rfl ready7461 end7461)
  (Report.merge
  (Report.done (k:=7462) (s:=s7462) job7462 rfl (fun auth => Packet.bind _rule auth ready7462 (g:=core7462) (D:=vol7462) rfl rfl good7462 pass7462))
  (Report.complete (k:=7463) (s:=s7463) job7463 rfl ready7463 end7463))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7464) (s:=s7464) job7464 rfl ready7464 end7464)
  (Report.merge
  (Report.complete (k:=7465) (s:=s7465) job7465 rfl ready7465 end7465)
  (Report.complete (k:=7466) (s:=s7466) job7466 rfl ready7466 end7466)))
  (Report.merge
  (Report.complete (k:=7467) (s:=s7467) job7467 rfl ready7467 end7467)
  (Report.merge
  (Report.complete (k:=7468) (s:=s7468) job7468 rfl ready7468 end7468)
  (Report.done (k:=7469) (s:=s7469) job7469 rfl (fun auth => Packet.bind _rule auth ready7469 (g:=core7469) (D:=vol7469) rfl rfl good7469 pass7469)))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7470) (s:=s7470) job7470 rfl ready7470 end7470)
  (Report.merge
  (Report.skip job7471 rfl)
  (Report.complete (k:=7472) (s:=s7472) job7472 rfl ready7472 end7472)))
  (Report.merge
  (Report.complete (k:=7473) (s:=s7473) job7473 rfl ready7473 end7473)
  (Report.merge
  (Report.complete (k:=7474) (s:=s7474) job7474 rfl ready7474 end7474)
  (Report.skip job7475 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=7476) (s:=s7476) job7476 rfl (fun auth => Packet.bind _rule auth ready7476 (g:=core7476) (D:=vol7476) rfl rfl good7476 pass7476))
  (Report.merge
  (Report.complete (k:=7477) (s:=s7477) job7477 rfl ready7477 end7477)
  (Report.complete (k:=7478) (s:=s7478) job7478 rfl ready7478 end7478)))
  (Report.merge
  (Report.done (k:=7479) (s:=s7479) job7479 rfl (fun auth => Packet.bind _rule auth ready7479 (g:=core7479) (D:=vol7479) rfl rfl good7479 pass7479))
  (Report.merge
  (Report.complete (k:=7480) (s:=s7480) job7480 rfl ready7480 end7480)
  (Report.done (k:=7481) (s:=s7481) job7481 rfl (fun auth => Packet.bind _rule auth ready7481 (g:=core7481) (D:=vol7481) rfl rfl good7481 pass7481)))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7482) (s:=s7482) job7482 rfl ready7482 end7482)
  (Report.merge
  (Report.complete (k:=7483) (s:=s7483) job7483 rfl ready7483 end7483)
  (Report.done (k:=7484) (s:=s7484) job7484 rfl (fun auth => Packet.bind _rule auth ready7484 (g:=core7484) (D:=vol7484) rfl rfl good7484 pass7484))))
  (Report.merge
  (Report.complete (k:=7485) (s:=s7485) job7485 rfl ready7485 end7485)
  (Report.merge
  (Report.complete (k:=7486) (s:=s7486) job7486 rfl ready7486 end7486)
  (Report.complete (k:=7487) (s:=s7487) job7487 rfl ready7487 end7487))))))))

end Upper29.Cover.Ends.Fast

namespace Upper29.Cover.Ends.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

noncomputable def report078 (_rule : ShortRule) : Report deck078 :=
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7488) (s:=s7488) job7488 rfl ready7488 end7488)
  (Report.merge
  (Report.skip job7489 rfl)
  (Report.complete (k:=7490) (s:=s7490) job7490 rfl ready7490 end7490)))
  (Report.merge
  (Report.complete (k:=7491) (s:=s7491) job7491 rfl ready7491 end7491)
  (Report.merge
  (Report.complete (k:=7492) (s:=s7492) job7492 rfl ready7492 end7492)
  (Report.complete (k:=7493) (s:=s7493) job7493 rfl ready7493 end7493))))
  (Report.merge
  (Report.merge
  (Report.skip job7494 rfl)
  (Report.merge
  (Report.skip job7495 rfl)
  (Report.skip job7496 rfl)))
  (Report.merge
  (Report.complete (k:=7497) (s:=s7497) job7497 rfl ready7497 end7497)
  (Report.merge
  (Report.complete (k:=7498) (s:=s7498) job7498 rfl ready7498 end7498)
  (Report.complete (k:=7499) (s:=s7499) job7499 rfl ready7499 end7499)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7500) (s:=s7500) job7500 rfl ready7500 end7500)
  (Report.merge
  (Report.complete (k:=7501) (s:=s7501) job7501 rfl ready7501 end7501)
  (Report.complete (k:=7502) (s:=s7502) job7502 rfl ready7502 end7502)))
  (Report.merge
  (Report.complete (k:=7503) (s:=s7503) job7503 rfl ready7503 end7503)
  (Report.merge
  (Report.complete (k:=7504) (s:=s7504) job7504 rfl ready7504 end7504)
  (Report.complete (k:=7505) (s:=s7505) job7505 rfl ready7505 end7505))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7506) (s:=s7506) job7506 rfl ready7506 end7506)
  (Report.merge
  (Report.complete (k:=7507) (s:=s7507) job7507 rfl ready7507 end7507)
  (Report.skip job7508 rfl)))
  (Report.merge
  (Report.skip job7509 rfl)
  (Report.merge
  (Report.skip job7510 rfl)
  (Report.complete (k:=7511) (s:=s7511) job7511 rfl ready7511 end7511))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=7512) (s:=s7512) job7512 rfl (fun auth => Packet.bind _rule auth ready7512 (g:=core7512) (D:=vol7512) rfl rfl good7512 pass7512))
  (Report.merge
  (Report.complete (k:=7513) (s:=s7513) job7513 rfl ready7513 end7513)
  (Report.done (k:=7514) (s:=s7514) job7514 rfl (fun auth => Packet.bind _rule auth ready7514 (g:=core7514) (D:=vol7514) rfl rfl good7514 pass7514))))
  (Report.merge
  (Report.complete (k:=7515) (s:=s7515) job7515 rfl ready7515 end7515)
  (Report.merge
  (Report.complete (k:=7516) (s:=s7516) job7516 rfl ready7516 end7516)
  (Report.complete (k:=7517) (s:=s7517) job7517 rfl ready7517 end7517))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7518) (s:=s7518) job7518 rfl ready7518 end7518)
  (Report.merge
  (Report.complete (k:=7519) (s:=s7519) job7519 rfl ready7519 end7519)
  (Report.complete (k:=7520) (s:=s7520) job7520 rfl ready7520 end7520)))
  (Report.merge
  (Report.done (k:=7521) (s:=s7521) job7521 rfl (fun auth => Packet.bind _rule auth ready7521 (g:=core7521) (D:=vol7521) rfl rfl good7521 pass7521))
  (Report.merge
  (Report.complete (k:=7522) (s:=s7522) job7522 rfl ready7522 end7522)
  (Report.skip job7523 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7524) (s:=s7524) job7524 rfl ready7524 end7524)
  (Report.merge
  (Report.done (k:=7525) (s:=s7525) job7525 rfl (fun auth => Packet.bind _rule auth ready7525 (g:=core7525) (D:=vol7525) rfl rfl good7525 pass7525))
  (Report.complete (k:=7526) (s:=s7526) job7526 rfl ready7526 end7526)))
  (Report.merge
  (Report.complete (k:=7527) (s:=s7527) job7527 rfl ready7527 end7527)
  (Report.merge
  (Report.complete (k:=7528) (s:=s7528) job7528 rfl ready7528 end7528)
  (Report.complete (k:=7529) (s:=s7529) job7529 rfl ready7529 end7529))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7530) (s:=s7530) job7530 rfl ready7530 end7530)
  (Report.merge
  (Report.complete (k:=7531) (s:=s7531) job7531 rfl ready7531 end7531)
  (Report.complete (k:=7532) (s:=s7532) job7532 rfl ready7532 end7532)))
  (Report.merge
  (Report.complete (k:=7533) (s:=s7533) job7533 rfl ready7533 end7533)
  (Report.merge
  (Report.complete (k:=7534) (s:=s7534) job7534 rfl ready7534 end7534)
  (Report.complete (k:=7535) (s:=s7535) job7535 rfl ready7535 end7535)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job7536 rfl)
  (Report.merge
  (Report.complete (k:=7537) (s:=s7537) job7537 rfl ready7537 end7537)
  (Report.complete (k:=7538) (s:=s7538) job7538 rfl ready7538 end7538)))
  (Report.merge
  (Report.skip job7539 rfl)
  (Report.merge
  (Report.skip job7540 rfl)
  (Report.complete (k:=7541) (s:=s7541) job7541 rfl ready7541 end7541))))
  (Report.merge
  (Report.merge
  (Report.skip job7542 rfl)
  (Report.merge
  (Report.complete (k:=7543) (s:=s7543) job7543 rfl ready7543 end7543)
  (Report.skip job7544 rfl)))
  (Report.merge
  (Report.complete (k:=7545) (s:=s7545) job7545 rfl ready7545 end7545)
  (Report.merge
  (Report.complete (k:=7546) (s:=s7546) job7546 rfl ready7546 end7546)
  (Report.complete (k:=7547) (s:=s7547) job7547 rfl ready7547 end7547)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job7548 rfl)
  (Report.merge
  (Report.skip job7549 rfl)
  (Report.complete (k:=7550) (s:=s7550) job7550 rfl ready7550 end7550)))
  (Report.merge
  (Report.skip job7551 rfl)
  (Report.merge
  (Report.skip job7552 rfl)
  (Report.complete (k:=7553) (s:=s7553) job7553 rfl ready7553 end7553))))
  (Report.merge
  (Report.merge
  (Report.skip job7554 rfl)
  (Report.merge
  (Report.skip job7555 rfl)
  (Report.skip job7556 rfl)))
  (Report.merge
  (Report.complete (k:=7557) (s:=s7557) job7557 rfl ready7557 end7557)
  (Report.merge
  (Report.complete (k:=7558) (s:=s7558) job7558 rfl ready7558 end7558)
  (Report.complete (k:=7559) (s:=s7559) job7559 rfl ready7559 end7559))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7560) (s:=s7560) job7560 rfl ready7560 end7560)
  (Report.merge
  (Report.complete (k:=7561) (s:=s7561) job7561 rfl ready7561 end7561)
  (Report.skip job7562 rfl)))
  (Report.merge
  (Report.complete (k:=7563) (s:=s7563) job7563 rfl ready7563 end7563)
  (Report.merge
  (Report.complete (k:=7564) (s:=s7564) job7564 rfl ready7564 end7564)
  (Report.complete (k:=7565) (s:=s7565) job7565 rfl ready7565 end7565))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7566) (s:=s7566) job7566 rfl ready7566 end7566)
  (Report.merge
  (Report.complete (k:=7567) (s:=s7567) job7567 rfl ready7567 end7567)
  (Report.complete (k:=7568) (s:=s7568) job7568 rfl ready7568 end7568)))
  (Report.merge
  (Report.complete (k:=7569) (s:=s7569) job7569 rfl ready7569 end7569)
  (Report.merge
  (Report.complete (k:=7570) (s:=s7570) job7570 rfl ready7570 end7570)
  (Report.complete (k:=7571) (s:=s7571) job7571 rfl ready7571 end7571)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7572) (s:=s7572) job7572 rfl ready7572 end7572)
  (Report.merge
  (Report.complete (k:=7573) (s:=s7573) job7573 rfl ready7573 end7573)
  (Report.complete (k:=7574) (s:=s7574) job7574 rfl ready7574 end7574)))
  (Report.merge
  (Report.complete (k:=7575) (s:=s7575) job7575 rfl ready7575 end7575)
  (Report.merge
  (Report.complete (k:=7576) (s:=s7576) job7576 rfl ready7576 end7576)
  (Report.complete (k:=7577) (s:=s7577) job7577 rfl ready7577 end7577))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7578) (s:=s7578) job7578 rfl ready7578 end7578)
  (Report.merge
  (Report.complete (k:=7579) (s:=s7579) job7579 rfl ready7579 end7579)
  (Report.complete (k:=7580) (s:=s7580) job7580 rfl ready7580 end7580)))
  (Report.merge
  (Report.complete (k:=7581) (s:=s7581) job7581 rfl ready7581 end7581)
  (Report.merge
  (Report.complete (k:=7582) (s:=s7582) job7582 rfl ready7582 end7582)
  (Report.complete (k:=7583) (s:=s7583) job7583 rfl ready7583 end7583))))))))

end Upper29.Cover.Ends.Fast

namespace Upper29.Cover.Ends.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

noncomputable def report079 (_rule : ShortRule) : Report deck079 :=
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7584) (s:=s7584) job7584 rfl ready7584 end7584)
  (Report.merge
  (Report.complete (k:=7585) (s:=s7585) job7585 rfl ready7585 end7585)
  (Report.complete (k:=7586) (s:=s7586) job7586 rfl ready7586 end7586)))
  (Report.merge
  (Report.complete (k:=7587) (s:=s7587) job7587 rfl ready7587 end7587)
  (Report.merge
  (Report.done (k:=7588) (s:=s7588) job7588 rfl (fun auth => Packet.bind _rule auth ready7588 (g:=core7588) (D:=vol7588) rfl rfl good7588 pass7588))
  (Report.skip job7589 rfl))))
  (Report.merge
  (Report.merge
  (Report.done (k:=7590) (s:=s7590) job7590 rfl (fun auth => Packet.bind _rule auth ready7590 (g:=core7590) (D:=vol7590) rfl rfl good7590 pass7590))
  (Report.merge
  (Report.complete (k:=7591) (s:=s7591) job7591 rfl ready7591 end7591)
  (Report.done (k:=7592) (s:=s7592) job7592 rfl (fun auth => Packet.bind _rule auth ready7592 (g:=core7592) (D:=vol7592) rfl rfl good7592 pass7592))))
  (Report.merge
  (Report.complete (k:=7593) (s:=s7593) job7593 rfl ready7593 end7593)
  (Report.merge
  (Report.complete (k:=7594) (s:=s7594) job7594 rfl ready7594 end7594)
  (Report.done (k:=7595) (s:=s7595) job7595 rfl (fun auth => Packet.bind _rule auth ready7595 (g:=core7595) (D:=vol7595) rfl rfl good7595 pass7595))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7596) (s:=s7596) job7596 rfl ready7596 end7596)
  (Report.merge
  (Report.done (k:=7597) (s:=s7597) job7597 rfl (fun auth => Packet.bind _rule auth ready7597 (g:=core7597) (D:=vol7597) rfl rfl good7597 pass7597))
  (Report.skip job7598 rfl)))
  (Report.merge
  (Report.done (k:=7599) (s:=s7599) job7599 rfl (fun auth => Packet.bind _rule auth ready7599 (g:=core7599) (D:=vol7599) rfl rfl good7599 pass7599))
  (Report.merge
  (Report.complete (k:=7600) (s:=s7600) job7600 rfl ready7600 end7600)
  (Report.done (k:=7601) (s:=s7601) job7601 rfl (fun auth => Packet.bind _rule auth ready7601 (g:=core7601) (D:=vol7601) rfl rfl good7601 pass7601)))))
  (Report.merge
  (Report.merge
  (Report.done (k:=7602) (s:=s7602) job7602 rfl (fun auth => Packet.bind _rule auth ready7602 (g:=core7602) (D:=vol7602) rfl rfl good7602 pass7602))
  (Report.merge
  (Report.done (k:=7603) (s:=s7603) job7603 rfl (fun auth => Packet.bind _rule auth ready7603 (g:=core7603) (D:=vol7603) rfl rfl good7603 pass7603))
  (Report.done (k:=7604) (s:=s7604) job7604 rfl (fun auth => Packet.bind _rule auth ready7604 (g:=core7604) (D:=vol7604) rfl rfl good7604 pass7604))))
  (Report.merge
  (Report.done (k:=7605) (s:=s7605) job7605 rfl (fun auth => Packet.bind _rule auth ready7605 (g:=core7605) (D:=vol7605) rfl rfl good7605 pass7605))
  (Report.merge
  (Report.done (k:=7606) (s:=s7606) job7606 rfl (fun auth => Packet.bind _rule auth ready7606 (g:=core7606) (D:=vol7606) rfl rfl good7606 pass7606))
  (Report.skip job7607 rfl))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=7608) (s:=s7608) job7608 rfl (fun auth => Packet.bind _rule auth ready7608 (g:=core7608) (D:=vol7608) rfl rfl good7608 pass7608))
  (Report.merge
  (Report.skip job7609 rfl)
  (Report.done (k:=7610) (s:=s7610) job7610 rfl (fun auth => Packet.bind _rule auth ready7610 (g:=core7610) (D:=vol7610) rfl rfl good7610 pass7610))))
  (Report.merge
  (Report.complete (k:=7611) (s:=s7611) job7611 rfl ready7611 end7611)
  (Report.merge
  (Report.done (k:=7612) (s:=s7612) job7612 rfl (fun auth => Packet.bind _rule auth ready7612 (g:=core7612) (D:=vol7612) rfl rfl good7612 pass7612))
  (Report.complete (k:=7613) (s:=s7613) job7613 rfl ready7613 end7613))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7614) (s:=s7614) job7614 rfl ready7614 end7614)
  (Report.merge
  (Report.complete (k:=7615) (s:=s7615) job7615 rfl ready7615 end7615)
  (Report.skip job7616 rfl)))
  (Report.merge
  (Report.complete (k:=7617) (s:=s7617) job7617 rfl ready7617 end7617)
  (Report.merge
  (Report.complete (k:=7618) (s:=s7618) job7618 rfl ready7618 end7618)
  (Report.complete (k:=7619) (s:=s7619) job7619 rfl ready7619 end7619)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7620) (s:=s7620) job7620 rfl ready7620 end7620)
  (Report.merge
  (Report.done (k:=7621) (s:=s7621) job7621 rfl (fun auth => Packet.bind _rule auth ready7621 (g:=core7621) (D:=vol7621) rfl rfl good7621 pass7621))
  (Report.complete (k:=7622) (s:=s7622) job7622 rfl ready7622 end7622)))
  (Report.merge
  (Report.skip job7623 rfl)
  (Report.merge
  (Report.complete (k:=7624) (s:=s7624) job7624 rfl ready7624 end7624)
  (Report.done (k:=7625) (s:=s7625) job7625 rfl (fun auth => Packet.bind _rule auth ready7625 (g:=core7625) (D:=vol7625) rfl rfl good7625 pass7625)))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7626) (s:=s7626) job7626 rfl ready7626 end7626)
  (Report.merge
  (Report.done (k:=7627) (s:=s7627) job7627 rfl (fun auth => Packet.bind _rule auth ready7627 (g:=core7627) (D:=vol7627) rfl rfl good7627 pass7627))
  (Report.done (k:=7628) (s:=s7628) job7628 rfl (fun auth => Packet.bind _rule auth ready7628 (g:=core7628) (D:=vol7628) rfl rfl good7628 pass7628))))
  (Report.merge
  (Report.done (k:=7629) (s:=s7629) job7629 rfl (fun auth => Packet.bind _rule auth ready7629 (g:=core7629) (D:=vol7629) rfl rfl good7629 pass7629))
  (Report.merge
  (Report.complete (k:=7630) (s:=s7630) job7630 rfl ready7630 end7630)
  (Report.complete (k:=7631) (s:=s7631) job7631 rfl ready7631 end7631)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job7632 rfl)
  (Report.merge
  (Report.complete (k:=7633) (s:=s7633) job7633 rfl ready7633 end7633)
  (Report.complete (k:=7634) (s:=s7634) job7634 rfl ready7634 end7634)))
  (Report.merge
  (Report.complete (k:=7635) (s:=s7635) job7635 rfl ready7635 end7635)
  (Report.merge
  (Report.complete (k:=7636) (s:=s7636) job7636 rfl ready7636 end7636)
  (Report.skip job7637 rfl))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7638) (s:=s7638) job7638 rfl ready7638 end7638)
  (Report.merge
  (Report.skip job7639 rfl)
  (Report.complete (k:=7640) (s:=s7640) job7640 rfl ready7640 end7640)))
  (Report.merge
  (Report.complete (k:=7641) (s:=s7641) job7641 rfl ready7641 end7641)
  (Report.merge
  (Report.skip job7642 rfl)
  (Report.complete (k:=7643) (s:=s7643) job7643 rfl ready7643 end7643)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job7644 rfl)
  (Report.merge
  (Report.skip job7645 rfl)
  (Report.skip job7646 rfl)))
  (Report.merge
  (Report.skip job7647 rfl)
  (Report.merge
  (Report.skip job7648 rfl)
  (Report.complete (k:=7649) (s:=s7649) job7649 rfl ready7649 end7649))))
  (Report.merge
  (Report.merge
  (Report.skip job7650 rfl)
  (Report.merge
  (Report.complete (k:=7651) (s:=s7651) job7651 rfl ready7651 end7651)
  (Report.complete (k:=7652) (s:=s7652) job7652 rfl ready7652 end7652)))
  (Report.merge
  (Report.complete (k:=7653) (s:=s7653) job7653 rfl ready7653 end7653)
  (Report.merge
  (Report.skip job7654 rfl)
  (Report.skip job7655 rfl))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7656) (s:=s7656) job7656 rfl ready7656 end7656)
  (Report.merge
  (Report.complete (k:=7657) (s:=s7657) job7657 rfl ready7657 end7657)
  (Report.complete (k:=7658) (s:=s7658) job7658 rfl ready7658 end7658)))
  (Report.merge
  (Report.complete (k:=7659) (s:=s7659) job7659 rfl ready7659 end7659)
  (Report.merge
  (Report.complete (k:=7660) (s:=s7660) job7660 rfl ready7660 end7660)
  (Report.complete (k:=7661) (s:=s7661) job7661 rfl ready7661 end7661))))
  (Report.merge
  (Report.merge
  (Report.skip job7662 rfl)
  (Report.merge
  (Report.skip job7663 rfl)
  (Report.skip job7664 rfl)))
  (Report.merge
  (Report.skip job7665 rfl)
  (Report.merge
  (Report.skip job7666 rfl)
  (Report.skip job7667 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=7668) (s:=s7668) job7668 rfl (fun auth => Packet.bind _rule auth ready7668 (g:=core7668) (D:=vol7668) rfl rfl good7668 pass7668))
  (Report.merge
  (Report.complete (k:=7669) (s:=s7669) job7669 rfl ready7669 end7669)
  (Report.complete (k:=7670) (s:=s7670) job7670 rfl ready7670 end7670)))
  (Report.merge
  (Report.complete (k:=7671) (s:=s7671) job7671 rfl ready7671 end7671)
  (Report.merge
  (Report.complete (k:=7672) (s:=s7672) job7672 rfl ready7672 end7672)
  (Report.complete (k:=7673) (s:=s7673) job7673 rfl ready7673 end7673))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7674) (s:=s7674) job7674 rfl ready7674 end7674)
  (Report.merge
  (Report.done (k:=7675) (s:=s7675) job7675 rfl (fun auth => Packet.bind _rule auth ready7675 (g:=core7675) (D:=vol7675) rfl rfl good7675 pass7675))
  (Report.complete (k:=7676) (s:=s7676) job7676 rfl ready7676 end7676)))
  (Report.merge
  (Report.complete (k:=7677) (s:=s7677) job7677 rfl ready7677 end7677)
  (Report.merge
  (Report.done (k:=7678) (s:=s7678) job7678 rfl (fun auth => Packet.bind _rule auth ready7678 (g:=core7678) (D:=vol7678) rfl rfl good7678 pass7678))
  (Report.complete (k:=7679) (s:=s7679) job7679 rfl ready7679 end7679))))))))

end Upper29.Cover.Ends.Fast

namespace Upper29.Cover.Ends.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

noncomputable def report080 (_rule : ShortRule) : Report deck080 :=
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job7680 rfl)
  (Report.merge
  (Report.done (k:=7681) (s:=s7681) job7681 rfl (fun auth => Packet.bind _rule auth ready7681 (g:=core7681) (D:=vol7681) rfl rfl good7681 pass7681))
  (Report.complete (k:=7682) (s:=s7682) job7682 rfl ready7682 end7682)))
  (Report.merge
  (Report.complete (k:=7683) (s:=s7683) job7683 rfl ready7683 end7683)
  (Report.merge
  (Report.skip job7684 rfl)
  (Report.complete (k:=7685) (s:=s7685) job7685 rfl ready7685 end7685))))
  (Report.merge
  (Report.merge
  (Report.skip job7686 rfl)
  (Report.merge
  (Report.skip job7687 rfl)
  (Report.skip job7688 rfl)))
  (Report.merge
  (Report.skip job7689 rfl)
  (Report.merge
  (Report.skip job7690 rfl)
  (Report.skip job7691 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job7692 rfl)
  (Report.merge
  (Report.skip job7693 rfl)
  (Report.skip job7694 rfl)))
  (Report.merge
  (Report.skip job7695 rfl)
  (Report.merge
  (Report.skip job7696 rfl)
  (Report.skip job7697 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job7698 rfl)
  (Report.merge
  (Report.skip job7699 rfl)
  (Report.skip job7700 rfl)))
  (Report.merge
  (Report.complete (k:=7701) (s:=s7701) job7701 rfl ready7701 end7701)
  (Report.merge
  (Report.skip job7702 rfl)
  (Report.complete (k:=7703) (s:=s7703) job7703 rfl ready7703 end7703))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job7704 rfl)
  (Report.merge
  (Report.complete (k:=7705) (s:=s7705) job7705 rfl ready7705 end7705)
  (Report.complete (k:=7706) (s:=s7706) job7706 rfl ready7706 end7706)))
  (Report.merge
  (Report.skip job7707 rfl)
  (Report.merge
  (Report.complete (k:=7708) (s:=s7708) job7708 rfl ready7708 end7708)
  (Report.complete (k:=7709) (s:=s7709) job7709 rfl ready7709 end7709))))
  (Report.merge
  (Report.merge
  (Report.skip job7710 rfl)
  (Report.merge
  (Report.skip job7711 rfl)
  (Report.complete (k:=7712) (s:=s7712) job7712 rfl ready7712 end7712)))
  (Report.merge
  (Report.complete (k:=7713) (s:=s7713) job7713 rfl ready7713 end7713)
  (Report.merge
  (Report.skip job7714 rfl)
  (Report.skip job7715 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job7716 rfl)
  (Report.merge
  (Report.complete (k:=7717) (s:=s7717) job7717 rfl ready7717 end7717)
  (Report.complete (k:=7718) (s:=s7718) job7718 rfl ready7718 end7718)))
  (Report.merge
  (Report.complete (k:=7719) (s:=s7719) job7719 rfl ready7719 end7719)
  (Report.merge
  (Report.complete (k:=7720) (s:=s7720) job7720 rfl ready7720 end7720)
  (Report.skip job7721 rfl))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7722) (s:=s7722) job7722 rfl ready7722 end7722)
  (Report.merge
  (Report.complete (k:=7723) (s:=s7723) job7723 rfl ready7723 end7723)
  (Report.complete (k:=7724) (s:=s7724) job7724 rfl ready7724 end7724)))
  (Report.merge
  (Report.complete (k:=7725) (s:=s7725) job7725 rfl ready7725 end7725)
  (Report.merge
  (Report.skip job7726 rfl)
  (Report.skip job7727 rfl)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job7728 rfl)
  (Report.merge
  (Report.skip job7729 rfl)
  (Report.complete (k:=7730) (s:=s7730) job7730 rfl ready7730 end7730)))
  (Report.merge
  (Report.complete (k:=7731) (s:=s7731) job7731 rfl ready7731 end7731)
  (Report.merge
  (Report.complete (k:=7732) (s:=s7732) job7732 rfl ready7732 end7732)
  (Report.complete (k:=7733) (s:=s7733) job7733 rfl ready7733 end7733))))
  (Report.merge
  (Report.merge
  (Report.skip job7734 rfl)
  (Report.merge
  (Report.skip job7735 rfl)
  (Report.complete (k:=7736) (s:=s7736) job7736 rfl ready7736 end7736)))
  (Report.merge
  (Report.complete (k:=7737) (s:=s7737) job7737 rfl ready7737 end7737)
  (Report.merge
  (Report.complete (k:=7738) (s:=s7738) job7738 rfl ready7738 end7738)
  (Report.skip job7739 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job7740 rfl)
  (Report.merge
  (Report.skip job7741 rfl)
  (Report.complete (k:=7742) (s:=s7742) job7742 rfl ready7742 end7742)))
  (Report.merge
  (Report.complete (k:=7743) (s:=s7743) job7743 rfl ready7743 end7743)
  (Report.merge
  (Report.complete (k:=7744) (s:=s7744) job7744 rfl ready7744 end7744)
  (Report.skip job7745 rfl))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7746) (s:=s7746) job7746 rfl ready7746 end7746)
  (Report.merge
  (Report.skip job7747 rfl)
  (Report.complete (k:=7748) (s:=s7748) job7748 rfl ready7748 end7748)))
  (Report.merge
  (Report.skip job7749 rfl)
  (Report.merge
  (Report.skip job7750 rfl)
  (Report.complete (k:=7751) (s:=s7751) job7751 rfl ready7751 end7751))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job7752 rfl)
  (Report.merge
  (Report.skip job7753 rfl)
  (Report.complete (k:=7754) (s:=s7754) job7754 rfl ready7754 end7754)))
  (Report.merge
  (Report.skip job7755 rfl)
  (Report.merge
  (Report.complete (k:=7756) (s:=s7756) job7756 rfl ready7756 end7756)
  (Report.skip job7757 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job7758 rfl)
  (Report.merge
  (Report.complete (k:=7759) (s:=s7759) job7759 rfl ready7759 end7759)
  (Report.complete (k:=7760) (s:=s7760) job7760 rfl ready7760 end7760)))
  (Report.merge
  (Report.complete (k:=7761) (s:=s7761) job7761 rfl ready7761 end7761)
  (Report.merge
  (Report.complete (k:=7762) (s:=s7762) job7762 rfl ready7762 end7762)
  (Report.skip job7763 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7764) (s:=s7764) job7764 rfl ready7764 end7764)
  (Report.merge
  (Report.complete (k:=7765) (s:=s7765) job7765 rfl ready7765 end7765)
  (Report.complete (k:=7766) (s:=s7766) job7766 rfl ready7766 end7766)))
  (Report.merge
  (Report.skip job7767 rfl)
  (Report.merge
  (Report.complete (k:=7768) (s:=s7768) job7768 rfl ready7768 end7768)
  (Report.complete (k:=7769) (s:=s7769) job7769 rfl ready7769 end7769))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7770) (s:=s7770) job7770 rfl ready7770 end7770)
  (Report.merge
  (Report.skip job7771 rfl)
  (Report.complete (k:=7772) (s:=s7772) job7772 rfl ready7772 end7772)))
  (Report.merge
  (Report.complete (k:=7773) (s:=s7773) job7773 rfl ready7773 end7773)
  (Report.merge
  (Report.complete (k:=7774) (s:=s7774) job7774 rfl ready7774 end7774)
  (Report.skip job7775 rfl))))))))

end Upper29.Cover.Ends.Fast

namespace Upper29.Cover.Ends.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

noncomputable def report081 (_rule : ShortRule) : Report deck081 :=
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7776) (s:=s7776) job7776 rfl ready7776 end7776)
  (Report.merge
  (Report.skip job7777 rfl)
  (Report.complete (k:=7778) (s:=s7778) job7778 rfl ready7778 end7778)))
  (Report.merge
  (Report.skip job7779 rfl)
  (Report.merge
  (Report.complete (k:=7780) (s:=s7780) job7780 rfl ready7780 end7780)
  (Report.complete (k:=7781) (s:=s7781) job7781 rfl ready7781 end7781))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7782) (s:=s7782) job7782 rfl ready7782 end7782)
  (Report.merge
  (Report.skip job7783 rfl)
  (Report.skip job7784 rfl)))
  (Report.merge
  (Report.skip job7785 rfl)
  (Report.merge
  (Report.complete (k:=7786) (s:=s7786) job7786 rfl ready7786 end7786)
  (Report.skip job7787 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7788) (s:=s7788) job7788 rfl ready7788 end7788)
  (Report.merge
  (Report.complete (k:=7789) (s:=s7789) job7789 rfl ready7789 end7789)
  (Report.done (k:=7790) (s:=s7790) job7790 rfl (fun auth => Packet.bind _rule auth ready7790 (g:=core7790) (D:=vol7790) rfl rfl good7790 pass7790))))
  (Report.merge
  (Report.complete (k:=7791) (s:=s7791) job7791 rfl ready7791 end7791)
  (Report.merge
  (Report.complete (k:=7792) (s:=s7792) job7792 rfl ready7792 end7792)
  (Report.complete (k:=7793) (s:=s7793) job7793 rfl ready7793 end7793))))
  (Report.merge
  (Report.merge
  (Report.skip job7794 rfl)
  (Report.merge
  (Report.complete (k:=7795) (s:=s7795) job7795 rfl ready7795 end7795)
  (Report.complete (k:=7796) (s:=s7796) job7796 rfl ready7796 end7796)))
  (Report.merge
  (Report.complete (k:=7797) (s:=s7797) job7797 rfl ready7797 end7797)
  (Report.merge
  (Report.complete (k:=7798) (s:=s7798) job7798 rfl ready7798 end7798)
  (Report.complete (k:=7799) (s:=s7799) job7799 rfl ready7799 end7799))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7800) (s:=s7800) job7800 rfl ready7800 end7800)
  (Report.merge
  (Report.complete (k:=7801) (s:=s7801) job7801 rfl ready7801 end7801)
  (Report.complete (k:=7802) (s:=s7802) job7802 rfl ready7802 end7802)))
  (Report.merge
  (Report.complete (k:=7803) (s:=s7803) job7803 rfl ready7803 end7803)
  (Report.merge
  (Report.skip job7804 rfl)
  (Report.complete (k:=7805) (s:=s7805) job7805 rfl ready7805 end7805))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7806) (s:=s7806) job7806 rfl ready7806 end7806)
  (Report.merge
  (Report.skip job7807 rfl)
  (Report.complete (k:=7808) (s:=s7808) job7808 rfl ready7808 end7808)))
  (Report.merge
  (Report.complete (k:=7809) (s:=s7809) job7809 rfl ready7809 end7809)
  (Report.merge
  (Report.complete (k:=7810) (s:=s7810) job7810 rfl ready7810 end7810)
  (Report.skip job7811 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7812) (s:=s7812) job7812 rfl ready7812 end7812)
  (Report.merge
  (Report.skip job7813 rfl)
  (Report.complete (k:=7814) (s:=s7814) job7814 rfl ready7814 end7814)))
  (Report.merge
  (Report.skip job7815 rfl)
  (Report.merge
  (Report.complete (k:=7816) (s:=s7816) job7816 rfl ready7816 end7816)
  (Report.skip job7817 rfl))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7818) (s:=s7818) job7818 rfl ready7818 end7818)
  (Report.merge
  (Report.complete (k:=7819) (s:=s7819) job7819 rfl ready7819 end7819)
  (Report.skip job7820 rfl)))
  (Report.merge
  (Report.skip job7821 rfl)
  (Report.merge
  (Report.skip job7822 rfl)
  (Report.complete (k:=7823) (s:=s7823) job7823 rfl ready7823 end7823)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7824) (s:=s7824) job7824 rfl ready7824 end7824)
  (Report.merge
  (Report.complete (k:=7825) (s:=s7825) job7825 rfl ready7825 end7825)
  (Report.complete (k:=7826) (s:=s7826) job7826 rfl ready7826 end7826)))
  (Report.merge
  (Report.complete (k:=7827) (s:=s7827) job7827 rfl ready7827 end7827)
  (Report.merge
  (Report.complete (k:=7828) (s:=s7828) job7828 rfl ready7828 end7828)
  (Report.complete (k:=7829) (s:=s7829) job7829 rfl ready7829 end7829))))
  (Report.merge
  (Report.merge
  (Report.skip job7830 rfl)
  (Report.merge
  (Report.complete (k:=7831) (s:=s7831) job7831 rfl ready7831 end7831)
  (Report.complete (k:=7832) (s:=s7832) job7832 rfl ready7832 end7832)))
  (Report.merge
  (Report.complete (k:=7833) (s:=s7833) job7833 rfl ready7833 end7833)
  (Report.merge
  (Report.complete (k:=7834) (s:=s7834) job7834 rfl ready7834 end7834)
  (Report.skip job7835 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7836) (s:=s7836) job7836 rfl ready7836 end7836)
  (Report.merge
  (Report.complete (k:=7837) (s:=s7837) job7837 rfl ready7837 end7837)
  (Report.skip job7838 rfl)))
  (Report.merge
  (Report.complete (k:=7839) (s:=s7839) job7839 rfl ready7839 end7839)
  (Report.merge
  (Report.complete (k:=7840) (s:=s7840) job7840 rfl ready7840 end7840)
  (Report.complete (k:=7841) (s:=s7841) job7841 rfl ready7841 end7841))))
  (Report.merge
  (Report.merge
  (Report.done (k:=7842) (s:=s7842) job7842 rfl (fun auth => Packet.bind _rule auth ready7842 (g:=core7842) (D:=vol7842) rfl rfl good7842 pass7842))
  (Report.merge
  (Report.complete (k:=7843) (s:=s7843) job7843 rfl ready7843 end7843)
  (Report.complete (k:=7844) (s:=s7844) job7844 rfl ready7844 end7844)))
  (Report.merge
  (Report.complete (k:=7845) (s:=s7845) job7845 rfl ready7845 end7845)
  (Report.merge
  (Report.complete (k:=7846) (s:=s7846) job7846 rfl ready7846 end7846)
  (Report.done (k:=7847) (s:=s7847) job7847 rfl (fun auth => Packet.bind _rule auth ready7847 (g:=core7847) (D:=vol7847) rfl rfl good7847 pass7847)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=7848) (s:=s7848) job7848 rfl (fun auth => Packet.bind _rule auth ready7848 (g:=core7848) (D:=vol7848) rfl rfl good7848 pass7848))
  (Report.merge
  (Report.complete (k:=7849) (s:=s7849) job7849 rfl ready7849 end7849)
  (Report.complete (k:=7850) (s:=s7850) job7850 rfl ready7850 end7850)))
  (Report.merge
  (Report.done (k:=7851) (s:=s7851) job7851 rfl (fun auth => Packet.bind _rule auth ready7851 (g:=core7851) (D:=vol7851) rfl rfl good7851 pass7851))
  (Report.merge
  (Report.complete (k:=7852) (s:=s7852) job7852 rfl ready7852 end7852)
  (Report.complete (k:=7853) (s:=s7853) job7853 rfl ready7853 end7853))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7854) (s:=s7854) job7854 rfl ready7854 end7854)
  (Report.merge
  (Report.complete (k:=7855) (s:=s7855) job7855 rfl ready7855 end7855)
  (Report.complete (k:=7856) (s:=s7856) job7856 rfl ready7856 end7856)))
  (Report.merge
  (Report.complete (k:=7857) (s:=s7857) job7857 rfl ready7857 end7857)
  (Report.merge
  (Report.complete (k:=7858) (s:=s7858) job7858 rfl ready7858 end7858)
  (Report.complete (k:=7859) (s:=s7859) job7859 rfl ready7859 end7859)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7860) (s:=s7860) job7860 rfl ready7860 end7860)
  (Report.merge
  (Report.skip job7861 rfl)
  (Report.skip job7862 rfl)))
  (Report.merge
  (Report.skip job7863 rfl)
  (Report.merge
  (Report.complete (k:=7864) (s:=s7864) job7864 rfl ready7864 end7864)
  (Report.complete (k:=7865) (s:=s7865) job7865 rfl ready7865 end7865))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7866) (s:=s7866) job7866 rfl ready7866 end7866)
  (Report.merge
  (Report.complete (k:=7867) (s:=s7867) job7867 rfl ready7867 end7867)
  (Report.complete (k:=7868) (s:=s7868) job7868 rfl ready7868 end7868)))
  (Report.merge
  (Report.complete (k:=7869) (s:=s7869) job7869 rfl ready7869 end7869)
  (Report.merge
  (Report.complete (k:=7870) (s:=s7870) job7870 rfl ready7870 end7870)
  (Report.complete (k:=7871) (s:=s7871) job7871 rfl ready7871 end7871))))))))

end Upper29.Cover.Ends.Fast

namespace Upper29.Cover.Ends.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

noncomputable def report082 (_rule : ShortRule) : Report deck082 :=
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7872) (s:=s7872) job7872 rfl ready7872 end7872)
  (Report.merge
  (Report.skip job7873 rfl)
  (Report.complete (k:=7874) (s:=s7874) job7874 rfl ready7874 end7874)))
  (Report.merge
  (Report.complete (k:=7875) (s:=s7875) job7875 rfl ready7875 end7875)
  (Report.merge
  (Report.complete (k:=7876) (s:=s7876) job7876 rfl ready7876 end7876)
  (Report.skip job7877 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job7878 rfl)
  (Report.merge
  (Report.complete (k:=7879) (s:=s7879) job7879 rfl ready7879 end7879)
  (Report.skip job7880 rfl)))
  (Report.merge
  (Report.skip job7881 rfl)
  (Report.merge
  (Report.complete (k:=7882) (s:=s7882) job7882 rfl ready7882 end7882)
  (Report.skip job7883 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7884) (s:=s7884) job7884 rfl ready7884 end7884)
  (Report.merge
  (Report.skip job7885 rfl)
  (Report.skip job7886 rfl)))
  (Report.merge
  (Report.skip job7887 rfl)
  (Report.merge
  (Report.complete (k:=7888) (s:=s7888) job7888 rfl ready7888 end7888)
  (Report.complete (k:=7889) (s:=s7889) job7889 rfl ready7889 end7889))))
  (Report.merge
  (Report.merge
  (Report.skip job7890 rfl)
  (Report.merge
  (Report.skip job7891 rfl)
  (Report.skip job7892 rfl)))
  (Report.merge
  (Report.skip job7893 rfl)
  (Report.merge
  (Report.skip job7894 rfl)
  (Report.skip job7895 rfl))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job7896 rfl)
  (Report.merge
  (Report.skip job7897 rfl)
  (Report.skip job7898 rfl)))
  (Report.merge
  (Report.skip job7899 rfl)
  (Report.merge
  (Report.skip job7900 rfl)
  (Report.skip job7901 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job7902 rfl)
  (Report.merge
  (Report.complete (k:=7903) (s:=s7903) job7903 rfl ready7903 end7903)
  (Report.skip job7904 rfl)))
  (Report.merge
  (Report.skip job7905 rfl)
  (Report.merge
  (Report.complete (k:=7906) (s:=s7906) job7906 rfl ready7906 end7906)
  (Report.skip job7907 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7908) (s:=s7908) job7908 rfl ready7908 end7908)
  (Report.merge
  (Report.complete (k:=7909) (s:=s7909) job7909 rfl ready7909 end7909)
  (Report.skip job7910 rfl)))
  (Report.merge
  (Report.skip job7911 rfl)
  (Report.merge
  (Report.complete (k:=7912) (s:=s7912) job7912 rfl ready7912 end7912)
  (Report.skip job7913 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job7914 rfl)
  (Report.merge
  (Report.complete (k:=7915) (s:=s7915) job7915 rfl ready7915 end7915)
  (Report.complete (k:=7916) (s:=s7916) job7916 rfl ready7916 end7916)))
  (Report.merge
  (Report.complete (k:=7917) (s:=s7917) job7917 rfl ready7917 end7917)
  (Report.merge
  (Report.skip job7918 rfl)
  (Report.skip job7919 rfl)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7920) (s:=s7920) job7920 rfl ready7920 end7920)
  (Report.merge
  (Report.complete (k:=7921) (s:=s7921) job7921 rfl ready7921 end7921)
  (Report.skip job7922 rfl)))
  (Report.merge
  (Report.complete (k:=7923) (s:=s7923) job7923 rfl ready7923 end7923)
  (Report.merge
  (Report.complete (k:=7924) (s:=s7924) job7924 rfl ready7924 end7924)
  (Report.skip job7925 rfl))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7926) (s:=s7926) job7926 rfl ready7926 end7926)
  (Report.merge
  (Report.skip job7927 rfl)
  (Report.skip job7928 rfl)))
  (Report.merge
  (Report.complete (k:=7929) (s:=s7929) job7929 rfl ready7929 end7929)
  (Report.merge
  (Report.skip job7930 rfl)
  (Report.skip job7931 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job7932 rfl)
  (Report.merge
  (Report.skip job7933 rfl)
  (Report.skip job7934 rfl)))
  (Report.merge
  (Report.complete (k:=7935) (s:=s7935) job7935 rfl ready7935 end7935)
  (Report.merge
  (Report.skip job7936 rfl)
  (Report.skip job7937 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job7938 rfl)
  (Report.merge
  (Report.skip job7939 rfl)
  (Report.complete (k:=7940) (s:=s7940) job7940 rfl ready7940 end7940)))
  (Report.merge
  (Report.skip job7941 rfl)
  (Report.merge
  (Report.skip job7942 rfl)
  (Report.skip job7943 rfl))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job7944 rfl)
  (Report.merge
  (Report.skip job7945 rfl)
  (Report.skip job7946 rfl)))
  (Report.merge
  (Report.skip job7947 rfl)
  (Report.merge
  (Report.skip job7948 rfl)
  (Report.skip job7949 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job7950 rfl)
  (Report.merge
  (Report.skip job7951 rfl)
  (Report.skip job7952 rfl)))
  (Report.merge
  (Report.skip job7953 rfl)
  (Report.merge
  (Report.skip job7954 rfl)
  (Report.skip job7955 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job7956 rfl)
  (Report.merge
  (Report.skip job7957 rfl)
  (Report.complete (k:=7958) (s:=s7958) job7958 rfl ready7958 end7958)))
  (Report.merge
  (Report.complete (k:=7959) (s:=s7959) job7959 rfl ready7959 end7959)
  (Report.merge
  (Report.complete (k:=7960) (s:=s7960) job7960 rfl ready7960 end7960)
  (Report.complete (k:=7961) (s:=s7961) job7961 rfl ready7961 end7961))))
  (Report.merge
  (Report.merge
  (Report.skip job7962 rfl)
  (Report.merge
  (Report.skip job7963 rfl)
  (Report.skip job7964 rfl)))
  (Report.merge
  (Report.complete (k:=7965) (s:=s7965) job7965 rfl ready7965 end7965)
  (Report.merge
  (Report.complete (k:=7966) (s:=s7966) job7966 rfl ready7966 end7966)
  (Report.complete (k:=7967) (s:=s7967) job7967 rfl ready7967 end7967))))))))

end Upper29.Cover.Ends.Fast

namespace Upper29.Cover.Ends.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

noncomputable def report083 (_rule : ShortRule) : Report deck083 :=
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7968) (s:=s7968) job7968 rfl ready7968 end7968)
  (Report.merge
  (Report.complete (k:=7969) (s:=s7969) job7969 rfl ready7969 end7969)
  (Report.skip job7970 rfl)))
  (Report.merge
  (Report.complete (k:=7971) (s:=s7971) job7971 rfl ready7971 end7971)
  (Report.merge
  (Report.complete (k:=7972) (s:=s7972) job7972 rfl ready7972 end7972)
  (Report.complete (k:=7973) (s:=s7973) job7973 rfl ready7973 end7973))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=7974) (s:=s7974) job7974 rfl ready7974 end7974)
  (Report.merge
  (Report.complete (k:=7975) (s:=s7975) job7975 rfl ready7975 end7975)
  (Report.skip job7976 rfl)))
  (Report.merge
  (Report.complete (k:=7977) (s:=s7977) job7977 rfl ready7977 end7977)
  (Report.merge
  (Report.complete (k:=7978) (s:=s7978) job7978 rfl ready7978 end7978)
  (Report.complete (k:=7979) (s:=s7979) job7979 rfl ready7979 end7979)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7980) (s:=s7980) job7980 rfl ready7980 end7980)
  (Report.merge
  (Report.skip job7981 rfl)
  (Report.skip job7982 rfl)))
  (Report.merge
  (Report.complete (k:=7983) (s:=s7983) job7983 rfl ready7983 end7983)
  (Report.merge
  (Report.skip job7984 rfl)
  (Report.complete (k:=7985) (s:=s7985) job7985 rfl ready7985 end7985))))
  (Report.merge
  (Report.merge
  (Report.skip job7986 rfl)
  (Report.merge
  (Report.skip job7987 rfl)
  (Report.complete (k:=7988) (s:=s7988) job7988 rfl ready7988 end7988)))
  (Report.merge
  (Report.complete (k:=7989) (s:=s7989) job7989 rfl ready7989 end7989)
  (Report.merge
  (Report.skip job7990 rfl)
  (Report.skip job7991 rfl))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=7992) (s:=s7992) job7992 rfl ready7992 end7992)
  (Report.merge
  (Report.skip job7993 rfl)
  (Report.complete (k:=7994) (s:=s7994) job7994 rfl ready7994 end7994)))
  (Report.merge
  (Report.skip job7995 rfl)
  (Report.merge
  (Report.complete (k:=7996) (s:=s7996) job7996 rfl ready7996 end7996)
  (Report.complete (k:=7997) (s:=s7997) job7997 rfl ready7997 end7997))))
  (Report.merge
  (Report.merge
  (Report.skip job7998 rfl)
  (Report.merge
  (Report.skip job7999 rfl)
  (Report.complete (k:=8000) (s:=s8000) job8000 rfl ready8000 end8000)))
  (Report.merge
  (Report.skip job8001 rfl)
  (Report.merge
  (Report.complete (k:=8002) (s:=s8002) job8002 rfl ready8002 end8002)
  (Report.skip job8003 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job8004 rfl)
  (Report.merge
  (Report.complete (k:=8005) (s:=s8005) job8005 rfl ready8005 end8005)
  (Report.skip job8006 rfl)))
  (Report.merge
  (Report.skip job8007 rfl)
  (Report.merge
  (Report.skip job8008 rfl)
  (Report.skip job8009 rfl))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=8010) (s:=s8010) job8010 rfl ready8010 end8010)
  (Report.merge
  (Report.skip job8011 rfl)
  (Report.skip job8012 rfl)))
  (Report.merge
  (Report.complete (k:=8013) (s:=s8013) job8013 rfl ready8013 end8013)
  (Report.merge
  (Report.complete (k:=8014) (s:=s8014) job8014 rfl ready8014 end8014)
  (Report.skip job8015 rfl)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job8016 rfl)
  (Report.merge
  (Report.complete (k:=8017) (s:=s8017) job8017 rfl ready8017 end8017)
  (Report.complete (k:=8018) (s:=s8018) job8018 rfl ready8018 end8018)))
  (Report.merge
  (Report.complete (k:=8019) (s:=s8019) job8019 rfl ready8019 end8019)
  (Report.merge
  (Report.skip job8020 rfl)
  (Report.complete (k:=8021) (s:=s8021) job8021 rfl ready8021 end8021))))
  (Report.merge
  (Report.merge
  (Report.skip job8022 rfl)
  (Report.merge
  (Report.skip job8023 rfl)
  (Report.skip job8024 rfl)))
  (Report.merge
  (Report.skip job8025 rfl)
  (Report.merge
  (Report.skip job8026 rfl)
  (Report.skip job8027 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job8028 rfl)
  (Report.merge
  (Report.complete (k:=8029) (s:=s8029) job8029 rfl ready8029 end8029)
  (Report.skip job8030 rfl)))
  (Report.merge
  (Report.complete (k:=8031) (s:=s8031) job8031 rfl ready8031 end8031)
  (Report.merge
  (Report.skip job8032 rfl)
  (Report.skip job8033 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job8034 rfl)
  (Report.merge
  (Report.skip job8035 rfl)
  (Report.skip job8036 rfl)))
  (Report.merge
  (Report.complete (k:=8037) (s:=s8037) job8037 rfl ready8037 end8037)
  (Report.merge
  (Report.skip job8038 rfl)
  (Report.complete (k:=8039) (s:=s8039) job8039 rfl ready8039 end8039))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job8040 rfl)
  (Report.merge
  (Report.skip job8041 rfl)
  (Report.skip job8042 rfl)))
  (Report.merge
  (Report.skip job8043 rfl)
  (Report.merge
  (Report.skip job8044 rfl)
  (Report.skip job8045 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job8046 rfl)
  (Report.merge
  (Report.skip job8047 rfl)
  (Report.skip job8048 rfl)))
  (Report.merge
  (Report.skip job8049 rfl)
  (Report.merge
  (Report.skip job8050 rfl)
  (Report.complete (k:=8051) (s:=s8051) job8051 rfl ready8051 end8051)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job8052 rfl)
  (Report.merge
  (Report.skip job8053 rfl)
  (Report.skip job8054 rfl)))
  (Report.merge
  (Report.complete (k:=8055) (s:=s8055) job8055 rfl ready8055 end8055)
  (Report.merge
  (Report.skip job8056 rfl)
  (Report.complete (k:=8057) (s:=s8057) job8057 rfl ready8057 end8057))))
  (Report.merge
  (Report.merge
  (Report.skip job8058 rfl)
  (Report.merge
  (Report.skip job8059 rfl)
  (Report.complete (k:=8060) (s:=s8060) job8060 rfl ready8060 end8060)))
  (Report.merge
  (Report.skip job8061 rfl)
  (Report.merge
  (Report.complete (k:=8062) (s:=s8062) job8062 rfl ready8062 end8062)
  (Report.skip job8063 rfl))))))))

end Upper29.Cover.Ends.Fast

namespace Upper29.Cover.Ends.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

noncomputable def report084 (_rule : ShortRule) : Report deck084 :=
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job8064 rfl)
  (Report.skip job8065 rfl))
  (Report.merge
  (Report.skip job8066 rfl)
  (Report.merge
  (Report.skip job8067 rfl)
  (Report.skip job8068 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job8069 rfl)
  (Report.complete (k:=8070) (s:=s8070) job8070 rfl ready8070 end8070))
  (Report.merge
  (Report.skip job8071 rfl)
  (Report.merge
  (Report.skip job8072 rfl)
  (Report.skip job8073 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job8074 rfl)
  (Report.skip job8075 rfl))
  (Report.merge
  (Report.skip job8076 rfl)
  (Report.merge
  (Report.skip job8077 rfl)
  (Report.skip job8078 rfl))))
  (Report.merge
  (Report.merge
  (Report.skip job8079 rfl)
  (Report.skip job8080 rfl))
  (Report.merge
  (Report.skip job8081 rfl)
  (Report.merge
  (Report.skip job8082 rfl)
  (Report.skip job8083 rfl))))))

end Upper29.Cover.Ends.Fast
