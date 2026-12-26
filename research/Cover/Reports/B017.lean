import Cover.Bind
import Cover.Decks.G017
import Cover.Preflight.V136
import Cover.Preflight.V137
import Cover.Tails.T6528
import Cover.Tails.T6539
import Cover.Tails.T6543
import Cover.Tails.T6550
import Cover.Tails.T6551
import Cover.Tails.T6553
import Cover.Tails.T6580
import Cover.Tails.T6601
import Cover.Tails.T6609
import Cover.Tails.T6611
import Cover.Tails.T6612
import Cover.Tails.T6613
import Cover.Tails.T6614
import Cover.Tails.T6617
import Cover.Tails.T6619
import Cover.Tails.T6623
import Cover.Preflight.V138
import Cover.Preflight.V139
import Cover.Tails.T6625
import Cover.Tails.T6627
import Cover.Tails.T6630
import Cover.Tails.T6634
import Cover.Tails.T6637
import Cover.Tails.T6639
import Cover.Tails.T6640
import Cover.Tails.T6641
import Cover.Tails.T6642
import Cover.Tails.T6643
import Cover.Tails.T6645
import Cover.Tails.T6647
import Cover.Tails.T6649
import Cover.Tails.T6653
import Cover.Tails.T6654
import Cover.Tails.T6656
import Cover.Tails.T6660
import Cover.Tails.T6661
import Cover.Tails.T6664
import Cover.Tails.T6665
import Cover.Tails.T6666
import Cover.Tails.T6668
import Cover.Tails.T6669
import Cover.Tails.T6670
import Cover.Tails.T6671
import Cover.Tails.T6674
import Cover.Tails.T6680
import Cover.Tails.T6681
import Cover.Tails.T6684
import Cover.Tails.T6687
import Cover.Tails.T6688
import Cover.Tails.T6692
import Cover.Tails.T6693
import Cover.Tails.T6694
import Cover.Tails.T6695
import Cover.Tails.T6696
import Cover.Tails.T6698
import Cover.Tails.T6700
import Cover.Tails.T6703
import Cover.Tails.T6704
import Cover.Tails.T6706
import Cover.Tails.T6712
import Cover.Tails.T6713
import Cover.Tails.T6714
import Cover.Tails.T6716
import Cover.Tails.T6717
import Cover.Tails.T6718
import Cover.Preflight.V140
import Cover.Preflight.V141
import Cover.Star
import Cover.Tails.T6721
import Cover.Tails.T6722
import Cover.Tails.T6723
import Cover.Tails.T6725
import Cover.Tails.T6726
import Cover.Tails.T6730
import Cover.Tails.T6731
import Cover.Tails.T6733
import Cover.Tails.T6735
import Cover.Tails.T6737
import Cover.Tails.T6739
import Cover.Tails.T6742
import Cover.Tails.T6752
import Cover.Tails.T6754
import Cover.Tails.T6755
import Cover.Tails.T6756
import Cover.Tails.T6759
import Cover.Tails.T6760
import Cover.Tails.T6791
import Cover.Tails.T6798
import Cover.Tails.T6800
import Cover.Tails.T6807
import Cover.Tails.T6815
import Cover.Preflight.V142
import Cover.Preflight.V143
import Cover.Tails.T6818
import Cover.Tails.T6819
import Cover.Tails.T6820
import Cover.Tails.T6823
import Cover.Tails.T6824
import Cover.Tails.T6827
import Cover.Tails.T6828
import Cover.Tails.T6830
import Cover.Tails.T6831
import Cover.Tails.T6844
import Cover.Tails.T6846
import Cover.Tails.T6848
import Cover.Tails.T6854
import Cover.Tails.T6855
import Cover.Tails.T6856
import Cover.Tails.T6862
import Cover.Tails.T6864
import Cover.Tails.T6866
import Cover.Tails.T6869
import Cover.Tails.T6884
import Cover.Tails.T6891
import Cover.Tails.T6902
import Cover.Tails.T6904
import Cover.Tails.T6908

namespace Upper29.Cover.Ends.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

noncomputable def report068 (_rule : ShortRule) : Report deck068 :=
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6528) (s:=s6528) job6528 rfl (fun auth => Packet.bind _rule auth ready6528 (g:=core6528) (D:=vol6528) rfl rfl good6528 pass6528))
  (Report.merge
  (Report.complete (k:=6529) (s:=s6529) job6529 rfl ready6529 end6529)
  (Report.complete (k:=6530) (s:=s6530) job6530 rfl ready6530 end6530)))
  (Report.merge
  (Report.complete (k:=6531) (s:=s6531) job6531 rfl ready6531 end6531)
  (Report.merge
  (Report.complete (k:=6532) (s:=s6532) job6532 rfl ready6532 end6532)
  (Report.done (k:=6533) (s:=s6533) job6533 rfl (fun auth => Packet.bind _rule auth ready6533 (g:=core6533) (D:=vol6533) rfl rfl good6533 pass6533)))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6534) (s:=s6534) job6534 rfl (fun auth => Packet.bind _rule auth ready6534 (g:=core6534) (D:=vol6534) rfl rfl good6534 pass6534))
  (Report.merge
  (Report.done (k:=6535) (s:=s6535) job6535 rfl (fun auth => Packet.bind _rule auth ready6535 (g:=core6535) (D:=vol6535) rfl rfl good6535 pass6535))
  (Report.skip job6536 rfl)))
  (Report.merge
  (Report.complete (k:=6537) (s:=s6537) job6537 rfl ready6537 end6537)
  (Report.merge
  (Report.done (k:=6538) (s:=s6538) job6538 rfl (fun auth => Packet.bind _rule auth ready6538 (g:=core6538) (D:=vol6538) rfl rfl good6538 pass6538))
  (Report.done (k:=6539) (s:=s6539) job6539 rfl (fun auth => Packet.bind _rule auth ready6539 (g:=core6539) (D:=vol6539) rfl rfl good6539 pass6539))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6540) (s:=s6540) job6540 rfl (fun auth => Packet.bind _rule auth ready6540 (g:=core6540) (D:=vol6540) rfl rfl good6540 pass6540))
  (Report.merge
  (Report.done (k:=6541) (s:=s6541) job6541 rfl (fun auth => Packet.bind _rule auth ready6541 (g:=core6541) (D:=vol6541) rfl rfl good6541 pass6541))
  (Report.complete (k:=6542) (s:=s6542) job6542 rfl ready6542 end6542)))
  (Report.merge
  (Report.done (k:=6543) (s:=s6543) job6543 rfl (fun auth => Packet.bind _rule auth ready6543 (g:=core6543) (D:=vol6543) rfl rfl good6543 pass6543))
  (Report.merge
  (Report.done (k:=6544) (s:=s6544) job6544 rfl (fun auth => Packet.bind _rule auth ready6544 (g:=core6544) (D:=vol6544) rfl rfl good6544 pass6544))
  (Report.done (k:=6545) (s:=s6545) job6545 rfl (fun auth => Packet.bind _rule auth ready6545 (g:=core6545) (D:=vol6545) rfl rfl good6545 pass6545)))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6546) (s:=s6546) job6546 rfl (fun auth => Packet.bind _rule auth ready6546 (g:=core6546) (D:=vol6546) rfl rfl good6546 pass6546))
  (Report.merge
  (Report.complete (k:=6547) (s:=s6547) job6547 rfl ready6547 end6547)
  (Report.complete (k:=6548) (s:=s6548) job6548 rfl ready6548 end6548)))
  (Report.merge
  (Report.complete (k:=6549) (s:=s6549) job6549 rfl ready6549 end6549)
  (Report.merge
  (Report.done (k:=6550) (s:=s6550) job6550 rfl (fun auth => Packet.bind _rule auth ready6550 (g:=core6550) (D:=vol6550) rfl rfl good6550 pass6550))
  (Report.done (k:=6551) (s:=s6551) job6551 rfl (fun auth => Packet.bind _rule auth ready6551 (g:=core6551) (D:=vol6551) rfl rfl good6551 pass6551)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=6552) (s:=s6552) job6552 rfl ready6552 end6552)
  (Report.merge
  (Report.done (k:=6553) (s:=s6553) job6553 rfl (fun auth => Packet.bind _rule auth ready6553 (g:=core6553) (D:=vol6553) rfl rfl good6553 pass6553))
  (Report.done (k:=6554) (s:=s6554) job6554 rfl (fun auth => Packet.bind _rule auth ready6554 (g:=core6554) (D:=vol6554) rfl rfl good6554 pass6554))))
  (Report.merge
  (Report.done (k:=6555) (s:=s6555) job6555 rfl (fun auth => Packet.bind _rule auth ready6555 (g:=core6555) (D:=vol6555) rfl rfl good6555 pass6555))
  (Report.merge
  (Report.done (k:=6556) (s:=s6556) job6556 rfl (fun auth => Packet.bind _rule auth ready6556 (g:=core6556) (D:=vol6556) rfl rfl good6556 pass6556))
  (Report.done (k:=6557) (s:=s6557) job6557 rfl (fun auth => Packet.bind _rule auth ready6557 (g:=core6557) (D:=vol6557) rfl rfl good6557 pass6557)))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6558) (s:=s6558) job6558 rfl (fun auth => Packet.bind _rule auth ready6558 (g:=core6558) (D:=vol6558) rfl rfl good6558 pass6558))
  (Report.merge
  (Report.complete (k:=6559) (s:=s6559) job6559 rfl ready6559 end6559)
  (Report.done (k:=6560) (s:=s6560) job6560 rfl (fun auth => Packet.bind _rule auth ready6560 (g:=core6560) (D:=vol6560) rfl rfl good6560 pass6560))))
  (Report.merge
  (Report.complete (k:=6561) (s:=s6561) job6561 rfl ready6561 end6561)
  (Report.merge
  (Report.done (k:=6562) (s:=s6562) job6562 rfl (fun auth => Packet.bind _rule auth ready6562 (g:=core6562) (D:=vol6562) rfl rfl good6562 pass6562))
  (Report.complete (k:=6563) (s:=s6563) job6563 rfl ready6563 end6563)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=6564) (s:=s6564) job6564 rfl ready6564 end6564)
  (Report.merge
  (Report.done (k:=6565) (s:=s6565) job6565 rfl (fun auth => Packet.bind _rule auth ready6565 (g:=core6565) (D:=vol6565) rfl rfl good6565 pass6565))
  (Report.complete (k:=6566) (s:=s6566) job6566 rfl ready6566 end6566)))
  (Report.merge
  (Report.complete (k:=6567) (s:=s6567) job6567 rfl ready6567 end6567)
  (Report.merge
  (Report.skip job6568 rfl)
  (Report.complete (k:=6569) (s:=s6569) job6569 rfl ready6569 end6569))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=6570) (s:=s6570) job6570 rfl ready6570 end6570)
  (Report.merge
  (Report.complete (k:=6571) (s:=s6571) job6571 rfl ready6571 end6571)
  (Report.complete (k:=6572) (s:=s6572) job6572 rfl ready6572 end6572)))
  (Report.merge
  (Report.complete (k:=6573) (s:=s6573) job6573 rfl ready6573 end6573)
  (Report.merge
  (Report.done (k:=6574) (s:=s6574) job6574 rfl (fun auth => Packet.bind _rule auth ready6574 (g:=core6574) (D:=vol6574) rfl rfl good6574 pass6574))
  (Report.done (k:=6575) (s:=s6575) job6575 rfl (fun auth => Packet.bind _rule auth ready6575 (g:=core6575) (D:=vol6575) rfl rfl good6575 pass6575))))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=6576) (s:=s6576) job6576 rfl ready6576 end6576)
  (Report.merge
  (Report.complete (k:=6577) (s:=s6577) job6577 rfl ready6577 end6577)
  (Report.complete (k:=6578) (s:=s6578) job6578 rfl ready6578 end6578)))
  (Report.merge
  (Report.skip job6579 rfl)
  (Report.merge
  (Report.done (k:=6580) (s:=s6580) job6580 rfl (fun auth => Packet.bind _rule auth ready6580 (g:=core6580) (D:=vol6580) rfl rfl good6580 pass6580))
  (Report.complete (k:=6581) (s:=s6581) job6581 rfl ready6581 end6581))))
  (Report.merge
  (Report.merge
  (Report.skip job6582 rfl)
  (Report.merge
  (Report.complete (k:=6583) (s:=s6583) job6583 rfl ready6583 end6583)
  (Report.skip job6584 rfl)))
  (Report.merge
  (Report.done (k:=6585) (s:=s6585) job6585 rfl (fun auth => Packet.bind _rule auth ready6585 (g:=core6585) (D:=vol6585) rfl rfl good6585 pass6585))
  (Report.merge
  (Report.done (k:=6586) (s:=s6586) job6586 rfl (fun auth => Packet.bind _rule auth ready6586 (g:=core6586) (D:=vol6586) rfl rfl good6586 pass6586))
  (Report.skip job6587 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job6588 rfl)
  (Report.merge
  (Report.done (k:=6589) (s:=s6589) job6589 rfl (fun auth => Packet.bind _rule auth ready6589 (g:=core6589) (D:=vol6589) rfl rfl good6589 pass6589))
  (Report.done (k:=6590) (s:=s6590) job6590 rfl (fun auth => Packet.bind _rule auth ready6590 (g:=core6590) (D:=vol6590) rfl rfl good6590 pass6590))))
  (Report.merge
  (Report.complete (k:=6591) (s:=s6591) job6591 rfl ready6591 end6591)
  (Report.merge
  (Report.complete (k:=6592) (s:=s6592) job6592 rfl ready6592 end6592)
  (Report.done (k:=6593) (s:=s6593) job6593 rfl (fun auth => Packet.bind _rule auth ready6593 (g:=core6593) (D:=vol6593) rfl rfl good6593 pass6593)))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=6594) (s:=s6594) job6594 rfl ready6594 end6594)
  (Report.merge
  (Report.complete (k:=6595) (s:=s6595) job6595 rfl ready6595 end6595)
  (Report.complete (k:=6596) (s:=s6596) job6596 rfl ready6596 end6596)))
  (Report.merge
  (Report.complete (k:=6597) (s:=s6597) job6597 rfl ready6597 end6597)
  (Report.merge
  (Report.complete (k:=6598) (s:=s6598) job6598 rfl ready6598 end6598)
  (Report.done (k:=6599) (s:=s6599) job6599 rfl (fun auth => Packet.bind _rule auth ready6599 (g:=core6599) (D:=vol6599) rfl rfl good6599 pass6599)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6600) (s:=s6600) job6600 rfl (fun auth => Packet.bind _rule auth ready6600 (g:=core6600) (D:=vol6600) rfl rfl good6600 pass6600))
  (Report.merge
  (Report.done (k:=6601) (s:=s6601) job6601 rfl (fun auth => Packet.bind _rule auth ready6601 (g:=core6601) (D:=vol6601) rfl rfl good6601 pass6601))
  (Report.done (k:=6602) (s:=s6602) job6602 rfl (fun auth => Packet.bind _rule auth ready6602 (g:=core6602) (D:=vol6602) rfl rfl good6602 pass6602))))
  (Report.merge
  (Report.done (k:=6603) (s:=s6603) job6603 rfl (fun auth => Packet.bind _rule auth ready6603 (g:=core6603) (D:=vol6603) rfl rfl good6603 pass6603))
  (Report.merge
  (Report.done (k:=6604) (s:=s6604) job6604 rfl (fun auth => Packet.bind _rule auth ready6604 (g:=core6604) (D:=vol6604) rfl rfl good6604 pass6604))
  (Report.done (k:=6605) (s:=s6605) job6605 rfl (fun auth => Packet.bind _rule auth ready6605 (g:=core6605) (D:=vol6605) rfl rfl good6605 pass6605)))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6606) (s:=s6606) job6606 rfl (fun auth => Packet.bind _rule auth ready6606 (g:=core6606) (D:=vol6606) rfl rfl good6606 pass6606))
  (Report.merge
  (Report.complete (k:=6607) (s:=s6607) job6607 rfl ready6607 end6607)
  (Report.done (k:=6608) (s:=s6608) job6608 rfl (fun auth => Packet.bind _rule auth ready6608 (g:=core6608) (D:=vol6608) rfl rfl good6608 pass6608))))
  (Report.merge
  (Report.done (k:=6609) (s:=s6609) job6609 rfl (fun auth => Packet.bind _rule auth ready6609 (g:=core6609) (D:=vol6609) rfl rfl good6609 pass6609))
  (Report.merge
  (Report.complete (k:=6610) (s:=s6610) job6610 rfl ready6610 end6610)
  (Report.done (k:=6611) (s:=s6611) job6611 rfl (fun auth => Packet.bind _rule auth ready6611 (g:=core6611) (D:=vol6611) rfl rfl good6611 pass6611))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6612) (s:=s6612) job6612 rfl (fun auth => Packet.bind _rule auth ready6612 (g:=core6612) (D:=vol6612) rfl rfl good6612 pass6612))
  (Report.merge
  (Report.done (k:=6613) (s:=s6613) job6613 rfl (fun auth => Packet.bind _rule auth ready6613 (g:=core6613) (D:=vol6613) rfl rfl good6613 pass6613))
  (Report.done (k:=6614) (s:=s6614) job6614 rfl (fun auth => Packet.bind _rule auth ready6614 (g:=core6614) (D:=vol6614) rfl rfl good6614 pass6614))))
  (Report.merge
  (Report.done (k:=6615) (s:=s6615) job6615 rfl (fun auth => Packet.bind _rule auth ready6615 (g:=core6615) (D:=vol6615) rfl rfl good6615 pass6615))
  (Report.merge
  (Report.done (k:=6616) (s:=s6616) job6616 rfl (fun auth => Packet.bind _rule auth ready6616 (g:=core6616) (D:=vol6616) rfl rfl good6616 pass6616))
  (Report.done (k:=6617) (s:=s6617) job6617 rfl (fun auth => Packet.bind _rule auth ready6617 (g:=core6617) (D:=vol6617) rfl rfl good6617 pass6617)))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=6618) (s:=s6618) job6618 rfl ready6618 end6618)
  (Report.merge
  (Report.done (k:=6619) (s:=s6619) job6619 rfl (fun auth => Packet.bind _rule auth ready6619 (g:=core6619) (D:=vol6619) rfl rfl good6619 pass6619))
  (Report.complete (k:=6620) (s:=s6620) job6620 rfl ready6620 end6620)))
  (Report.merge
  (Report.done (k:=6621) (s:=s6621) job6621 rfl (fun auth => Packet.bind _rule auth ready6621 (g:=core6621) (D:=vol6621) rfl rfl good6621 pass6621))
  (Report.merge
  (Report.complete (k:=6622) (s:=s6622) job6622 rfl ready6622 end6622)
  (Report.done (k:=6623) (s:=s6623) job6623 rfl (fun auth => Packet.bind _rule auth ready6623 (g:=core6623) (D:=vol6623) rfl rfl good6623 pass6623)))))))))

end Upper29.Cover.Ends.Fast

namespace Upper29.Cover.Ends.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

noncomputable def report069 (_rule : ShortRule) : Report deck069 :=
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job6624 rfl)
  (Report.merge
  (Report.done (k:=6625) (s:=s6625) job6625 rfl (fun auth => Packet.bind _rule auth ready6625 (g:=core6625) (D:=vol6625) rfl rfl good6625 pass6625))
  (Report.done (k:=6626) (s:=s6626) job6626 rfl (fun auth => Packet.bind _rule auth ready6626 (g:=core6626) (D:=vol6626) rfl rfl good6626 pass6626))))
  (Report.merge
  (Report.done (k:=6627) (s:=s6627) job6627 rfl (fun auth => Packet.bind _rule auth ready6627 (g:=core6627) (D:=vol6627) rfl rfl good6627 pass6627))
  (Report.merge
  (Report.complete (k:=6628) (s:=s6628) job6628 rfl ready6628 end6628)
  (Report.complete (k:=6629) (s:=s6629) job6629 rfl ready6629 end6629))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6630) (s:=s6630) job6630 rfl (fun auth => Packet.bind _rule auth ready6630 (g:=core6630) (D:=vol6630) rfl rfl good6630 pass6630))
  (Report.merge
  (Report.done (k:=6631) (s:=s6631) job6631 rfl (fun auth => Packet.bind _rule auth ready6631 (g:=core6631) (D:=vol6631) rfl rfl good6631 pass6631))
  (Report.done (k:=6632) (s:=s6632) job6632 rfl (fun auth => Packet.bind _rule auth ready6632 (g:=core6632) (D:=vol6632) rfl rfl good6632 pass6632))))
  (Report.merge
  (Report.done (k:=6633) (s:=s6633) job6633 rfl (fun auth => Packet.bind _rule auth ready6633 (g:=core6633) (D:=vol6633) rfl rfl good6633 pass6633))
  (Report.merge
  (Report.done (k:=6634) (s:=s6634) job6634 rfl (fun auth => Packet.bind _rule auth ready6634 (g:=core6634) (D:=vol6634) rfl rfl good6634 pass6634))
  (Report.done (k:=6635) (s:=s6635) job6635 rfl (fun auth => Packet.bind _rule auth ready6635 (g:=core6635) (D:=vol6635) rfl rfl good6635 pass6635))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6636) (s:=s6636) job6636 rfl (fun auth => Packet.bind _rule auth ready6636 (g:=core6636) (D:=vol6636) rfl rfl good6636 pass6636))
  (Report.merge
  (Report.done (k:=6637) (s:=s6637) job6637 rfl (fun auth => Packet.bind _rule auth ready6637 (g:=core6637) (D:=vol6637) rfl rfl good6637 pass6637))
  (Report.complete (k:=6638) (s:=s6638) job6638 rfl ready6638 end6638)))
  (Report.merge
  (Report.done (k:=6639) (s:=s6639) job6639 rfl (fun auth => Packet.bind _rule auth ready6639 (g:=core6639) (D:=vol6639) rfl rfl good6639 pass6639))
  (Report.merge
  (Report.done (k:=6640) (s:=s6640) job6640 rfl (fun auth => Packet.bind _rule auth ready6640 (g:=core6640) (D:=vol6640) rfl rfl good6640 pass6640))
  (Report.done (k:=6641) (s:=s6641) job6641 rfl (fun auth => Packet.bind _rule auth ready6641 (g:=core6641) (D:=vol6641) rfl rfl good6641 pass6641)))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6642) (s:=s6642) job6642 rfl (fun auth => Packet.bind _rule auth ready6642 (g:=core6642) (D:=vol6642) rfl rfl good6642 pass6642))
  (Report.merge
  (Report.done (k:=6643) (s:=s6643) job6643 rfl (fun auth => Packet.bind _rule auth ready6643 (g:=core6643) (D:=vol6643) rfl rfl good6643 pass6643))
  (Report.complete (k:=6644) (s:=s6644) job6644 rfl ready6644 end6644)))
  (Report.merge
  (Report.done (k:=6645) (s:=s6645) job6645 rfl (fun auth => Packet.bind _rule auth ready6645 (g:=core6645) (D:=vol6645) rfl rfl good6645 pass6645))
  (Report.merge
  (Report.complete (k:=6646) (s:=s6646) job6646 rfl ready6646 end6646)
  (Report.done (k:=6647) (s:=s6647) job6647 rfl (fun auth => Packet.bind _rule auth ready6647 (g:=core6647) (D:=vol6647) rfl rfl good6647 pass6647)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6648) (s:=s6648) job6648 rfl (fun auth => Packet.bind _rule auth ready6648 (g:=core6648) (D:=vol6648) rfl rfl good6648 pass6648))
  (Report.merge
  (Report.done (k:=6649) (s:=s6649) job6649 rfl (fun auth => Packet.bind _rule auth ready6649 (g:=core6649) (D:=vol6649) rfl rfl good6649 pass6649))
  (Report.complete (k:=6650) (s:=s6650) job6650 rfl ready6650 end6650)))
  (Report.merge
  (Report.done (k:=6651) (s:=s6651) job6651 rfl (fun auth => Packet.bind _rule auth ready6651 (g:=core6651) (D:=vol6651) rfl rfl good6651 pass6651))
  (Report.merge
  (Report.skip job6652 rfl)
  (Report.done (k:=6653) (s:=s6653) job6653 rfl (fun auth => Packet.bind _rule auth ready6653 (g:=core6653) (D:=vol6653) rfl rfl good6653 pass6653)))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6654) (s:=s6654) job6654 rfl (fun auth => Packet.bind _rule auth (recovered6654 ready6654) (g:=core6654) (D:=vol6654) rfl rfl good6654 pass6654))
  (Report.merge
  (Report.complete (k:=6655) (s:=s6655) job6655 rfl ready6655 end6655)
  (Report.done (k:=6656) (s:=s6656) job6656 rfl (fun auth => Packet.bind _rule auth ready6656 (g:=core6656) (D:=vol6656) rfl rfl good6656 pass6656))))
  (Report.merge
  (Report.done (k:=6657) (s:=s6657) job6657 rfl (fun auth => Packet.bind _rule auth ready6657 (g:=core6657) (D:=vol6657) rfl rfl good6657 pass6657))
  (Report.merge
  (Report.done (k:=6658) (s:=s6658) job6658 rfl (fun auth => Packet.bind _rule auth ready6658 (g:=core6658) (D:=vol6658) rfl rfl good6658 pass6658))
  (Report.done (k:=6659) (s:=s6659) job6659 rfl (fun auth => Packet.bind _rule auth ready6659 (g:=core6659) (D:=vol6659) rfl rfl good6659 pass6659))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6660) (s:=s6660) job6660 rfl (fun auth => Packet.bind _rule auth ready6660 (g:=core6660) (D:=vol6660) rfl rfl good6660 pass6660))
  (Report.merge
  (Report.done (k:=6661) (s:=s6661) job6661 rfl (fun auth => Packet.bind _rule auth ready6661 (g:=core6661) (D:=vol6661) rfl rfl good6661 pass6661))
  (Report.done (k:=6662) (s:=s6662) job6662 rfl (fun auth => Packet.bind _rule auth ready6662 (g:=core6662) (D:=vol6662) rfl rfl good6662 pass6662))))
  (Report.merge
  (Report.done (k:=6663) (s:=s6663) job6663 rfl (fun auth => Packet.bind _rule auth ready6663 (g:=core6663) (D:=vol6663) rfl rfl good6663 pass6663))
  (Report.merge
  (Report.done (k:=6664) (s:=s6664) job6664 rfl (fun auth => Packet.bind _rule auth ready6664 (g:=core6664) (D:=vol6664) rfl rfl good6664 pass6664))
  (Report.done (k:=6665) (s:=s6665) job6665 rfl (fun auth => Packet.bind _rule auth ready6665 (g:=core6665) (D:=vol6665) rfl rfl good6665 pass6665)))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6666) (s:=s6666) job6666 rfl (fun auth => Packet.bind _rule auth ready6666 (g:=core6666) (D:=vol6666) rfl rfl good6666 pass6666))
  (Report.merge
  (Report.done (k:=6667) (s:=s6667) job6667 rfl (fun auth => Packet.bind _rule auth ready6667 (g:=core6667) (D:=vol6667) rfl rfl good6667 pass6667))
  (Report.done (k:=6668) (s:=s6668) job6668 rfl (fun auth => Packet.bind _rule auth ready6668 (g:=core6668) (D:=vol6668) rfl rfl good6668 pass6668))))
  (Report.merge
  (Report.done (k:=6669) (s:=s6669) job6669 rfl (fun auth => Packet.bind _rule auth ready6669 (g:=core6669) (D:=vol6669) rfl rfl good6669 pass6669))
  (Report.merge
  (Report.done (k:=6670) (s:=s6670) job6670 rfl (fun auth => Packet.bind _rule auth ready6670 (g:=core6670) (D:=vol6670) rfl rfl good6670 pass6670))
  (Report.done (k:=6671) (s:=s6671) job6671 rfl (fun auth => Packet.bind _rule auth ready6671 (g:=core6671) (D:=vol6671) rfl rfl good6671 pass6671))))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=6672) (s:=s6672) job6672 rfl ready6672 end6672)
  (Report.merge
  (Report.complete (k:=6673) (s:=s6673) job6673 rfl ready6673 end6673)
  (Report.done (k:=6674) (s:=s6674) job6674 rfl (fun auth => Packet.bind _rule auth ready6674 (g:=core6674) (D:=vol6674) rfl rfl good6674 pass6674))))
  (Report.merge
  (Report.done (k:=6675) (s:=s6675) job6675 rfl (fun auth => Packet.bind _rule auth ready6675 (g:=core6675) (D:=vol6675) rfl rfl good6675 pass6675))
  (Report.merge
  (Report.done (k:=6676) (s:=s6676) job6676 rfl (fun auth => Packet.bind _rule auth ready6676 (g:=core6676) (D:=vol6676) rfl rfl good6676 pass6676))
  (Report.done (k:=6677) (s:=s6677) job6677 rfl (fun auth => Packet.bind _rule auth ready6677 (g:=core6677) (D:=vol6677) rfl rfl good6677 pass6677)))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6678) (s:=s6678) job6678 rfl (fun auth => Packet.bind _rule auth ready6678 (g:=core6678) (D:=vol6678) rfl rfl good6678 pass6678))
  (Report.merge
  (Report.skip job6679 rfl)
  (Report.done (k:=6680) (s:=s6680) job6680 rfl (fun auth => Packet.bind _rule auth (widen6680 ready6680) (g:=core6680) (D:=vol6680) rfl rfl good6680 pass6680))))
  (Report.merge
  (Report.done (k:=6681) (s:=s6681) job6681 rfl (fun auth => Packet.bind _rule auth ready6681 (g:=core6681) (D:=vol6681) rfl rfl good6681 pass6681))
  (Report.merge
  (Report.complete (k:=6682) (s:=s6682) job6682 rfl ready6682 end6682)
  (Report.done (k:=6683) (s:=s6683) job6683 rfl (fun auth => Packet.bind _rule auth ready6683 (g:=core6683) (D:=vol6683) rfl rfl good6683 pass6683))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6684) (s:=s6684) job6684 rfl (fun auth => Packet.bind _rule auth ready6684 (g:=core6684) (D:=vol6684) rfl rfl good6684 pass6684))
  (Report.merge
  (Report.done (k:=6685) (s:=s6685) job6685 rfl (fun auth => Packet.bind _rule auth ready6685 (g:=core6685) (D:=vol6685) rfl rfl good6685 pass6685))
  (Report.complete (k:=6686) (s:=s6686) job6686 rfl ready6686 end6686)))
  (Report.merge
  (Report.done (k:=6687) (s:=s6687) job6687 rfl (fun auth => Packet.bind _rule auth (widen6687 ready6687) (g:=core6687) (D:=vol6687) rfl rfl good6687 pass6687))
  (Report.merge
  (Report.done (k:=6688) (s:=s6688) job6688 rfl (fun auth => Packet.bind _rule auth ready6688 (g:=core6688) (D:=vol6688) rfl rfl good6688 pass6688))
  (Report.complete (k:=6689) (s:=s6689) job6689 rfl ready6689 end6689))))
  (Report.merge
  (Report.merge
  (Report.skip job6690 rfl)
  (Report.merge
  (Report.complete (k:=6691) (s:=s6691) job6691 rfl ready6691 end6691)
  (Report.done (k:=6692) (s:=s6692) job6692 rfl (fun auth => Packet.bind _rule auth ready6692 (g:=core6692) (D:=vol6692) rfl rfl good6692 pass6692))))
  (Report.merge
  (Report.done (k:=6693) (s:=s6693) job6693 rfl (fun auth => Packet.bind _rule auth ready6693 (g:=core6693) (D:=vol6693) rfl rfl good6693 pass6693))
  (Report.merge
  (Report.done (k:=6694) (s:=s6694) job6694 rfl (fun auth => Packet.bind _rule auth (recovered6694 ready6694) (g:=core6694) (D:=vol6694) rfl rfl good6694 pass6694))
  (Report.done (k:=6695) (s:=s6695) job6695 rfl (fun auth => Packet.bind _rule auth ready6695 (g:=core6695) (D:=vol6695) rfl rfl good6695 pass6695)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6696) (s:=s6696) job6696 rfl (fun auth => Packet.bind _rule auth ready6696 (g:=core6696) (D:=vol6696) rfl rfl good6696 pass6696))
  (Report.merge
  (Report.done (k:=6697) (s:=s6697) job6697 rfl (fun auth => Packet.bind _rule auth ready6697 (g:=core6697) (D:=vol6697) rfl rfl good6697 pass6697))
  (Report.done (k:=6698) (s:=s6698) job6698 rfl (fun auth => Packet.bind _rule auth ready6698 (g:=core6698) (D:=vol6698) rfl rfl good6698 pass6698))))
  (Report.merge
  (Report.complete (k:=6699) (s:=s6699) job6699 rfl ready6699 end6699)
  (Report.merge
  (Report.done (k:=6700) (s:=s6700) job6700 rfl (fun auth => Packet.bind _rule auth ready6700 (g:=core6700) (D:=vol6700) rfl rfl good6700 pass6700))
  (Report.done (k:=6701) (s:=s6701) job6701 rfl (fun auth => Packet.bind _rule auth ready6701 (g:=core6701) (D:=vol6701) rfl rfl good6701 pass6701)))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=6702) (s:=s6702) job6702 rfl ready6702 end6702)
  (Report.merge
  (Report.done (k:=6703) (s:=s6703) job6703 rfl (fun auth => Packet.bind _rule auth ready6703 (g:=core6703) (D:=vol6703) rfl rfl good6703 pass6703))
  (Report.done (k:=6704) (s:=s6704) job6704 rfl (fun auth => Packet.bind _rule auth ready6704 (g:=core6704) (D:=vol6704) rfl rfl good6704 pass6704))))
  (Report.merge
  (Report.done (k:=6705) (s:=s6705) job6705 rfl (fun auth => Packet.bind _rule auth ready6705 (g:=core6705) (D:=vol6705) rfl rfl good6705 pass6705))
  (Report.merge
  (Report.done (k:=6706) (s:=s6706) job6706 rfl (fun auth => Packet.bind _rule auth ready6706 (g:=core6706) (D:=vol6706) rfl rfl good6706 pass6706))
  (Report.complete (k:=6707) (s:=s6707) job6707 rfl ready6707 end6707)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=6708) (s:=s6708) job6708 rfl ready6708 end6708)
  (Report.merge
  (Report.done (k:=6709) (s:=s6709) job6709 rfl (fun auth => Packet.bind _rule auth ready6709 (g:=core6709) (D:=vol6709) rfl rfl good6709 pass6709))
  (Report.done (k:=6710) (s:=s6710) job6710 rfl (fun auth => Packet.bind _rule auth ready6710 (g:=core6710) (D:=vol6710) rfl rfl good6710 pass6710))))
  (Report.merge
  (Report.skip job6711 rfl)
  (Report.merge
  (Report.done (k:=6712) (s:=s6712) job6712 rfl (fun auth => Packet.bind _rule auth ready6712 (g:=core6712) (D:=vol6712) rfl rfl good6712 pass6712))
  (Report.done (k:=6713) (s:=s6713) job6713 rfl (fun auth => Packet.bind _rule auth ready6713 (g:=core6713) (D:=vol6713) rfl rfl good6713 pass6713)))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6714) (s:=s6714) job6714 rfl (fun auth => Packet.bind _rule auth ready6714 (g:=core6714) (D:=vol6714) rfl rfl good6714 pass6714))
  (Report.merge
  (Report.skip job6715 rfl)
  (Report.done (k:=6716) (s:=s6716) job6716 rfl (fun auth => Packet.bind _rule auth ready6716 (g:=core6716) (D:=vol6716) rfl rfl good6716 pass6716))))
  (Report.merge
  (Report.done (k:=6717) (s:=s6717) job6717 rfl (fun auth => Packet.bind _rule auth ready6717 (g:=core6717) (D:=vol6717) rfl rfl good6717 pass6717))
  (Report.merge
  (Report.done (k:=6718) (s:=s6718) job6718 rfl (fun auth => Packet.bind _rule auth ready6718 (g:=core6718) (D:=vol6718) rfl rfl good6718 pass6718))
  (Report.skip job6719 rfl))))))))

end Upper29.Cover.Ends.Fast

namespace Upper29.Cover.Ends.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

noncomputable def report070 (_rule : ShortRule) : Report deck070 :=
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job6720 rfl)
  (Report.merge
  (Report.done (k:=6721) (s:=s6721) job6721 rfl (fun auth => Packet.bind _rule auth ready6721 (g:=core6721) (D:=vol6721) rfl rfl good6721 pass6721))
  (Report.done (k:=6722) (s:=s6722) job6722 rfl (fun auth => Packet.bind _rule auth ready6722 (g:=core6722) (D:=vol6722) rfl rfl good6722 pass6722))))
  (Report.merge
  (Report.done (k:=6723) (s:=s6723) job6723 rfl (fun auth => Packet.bind _rule auth ready6723 (g:=core6723) (D:=vol6723) rfl rfl good6723 pass6723))
  (Report.merge
  (Report.done (k:=6724) (s:=s6724) job6724 rfl (fun auth => Packet.bind _rule auth ready6724 (g:=core6724) (D:=vol6724) rfl rfl good6724 pass6724))
  (Report.done (k:=6725) (s:=s6725) job6725 rfl (fun auth => Packet.bind _rule auth ready6725 (g:=core6725) (D:=vol6725) rfl rfl good6725 pass6725)))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6726) (s:=s6726) job6726 rfl (fun auth => Packet.bind _rule auth ready6726 (g:=core6726) (D:=vol6726) rfl rfl good6726 pass6726))
  (Report.merge
  (Report.complete (k:=6727) (s:=s6727) job6727 rfl ready6727 end6727)
  (Report.done (k:=6728) (s:=s6728) job6728 rfl (fun auth => Packet.bind _rule auth ready6728 (g:=core6728) (D:=vol6728) rfl rfl good6728 pass6728))))
  (Report.merge
  (Report.done (k:=6729) (s:=s6729) job6729 rfl (fun auth => Packet.bind _rule auth ready6729 (g:=core6729) (D:=vol6729) rfl rfl good6729 pass6729))
  (Report.merge
  (Report.done (k:=6730) (s:=s6730) job6730 rfl (fun auth => Packet.bind _rule auth (widen6730 ready6730) (g:=core6730) (D:=vol6730) rfl rfl good6730 pass6730))
  (Report.done (k:=6731) (s:=s6731) job6731 rfl (fun auth => Packet.bind _rule auth ready6731 (g:=core6731) (D:=vol6731) rfl rfl good6731 pass6731))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=6732) (s:=s6732) job6732 rfl ready6732 end6732)
  (Report.merge
  (Report.done (k:=6733) (s:=s6733) job6733 rfl (fun auth => Packet.bind _rule auth ready6733 (g:=core6733) (D:=vol6733) rfl rfl good6733 pass6733))
  (Report.done (k:=6734) (s:=s6734) job6734 rfl (fun auth => Packet.bind _rule auth ready6734 (g:=core6734) (D:=vol6734) rfl rfl good6734 pass6734))))
  (Report.merge
  (Report.done (k:=6735) (s:=s6735) job6735 rfl (fun auth => Packet.bind _rule auth ready6735 (g:=core6735) (D:=vol6735) rfl rfl good6735 pass6735))
  (Report.merge
  (Report.complete (k:=6736) (s:=s6736) job6736 rfl ready6736 end6736)
  (Report.done (k:=6737) (s:=s6737) job6737 rfl (fun auth => Packet.bind _rule auth ready6737 (g:=core6737) (D:=vol6737) rfl rfl good6737 pass6737)))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6738) (s:=s6738) job6738 rfl (fun auth => Packet.bind _rule auth ready6738 (g:=core6738) (D:=vol6738) rfl rfl good6738 pass6738))
  (Report.merge
  (Report.done (k:=6739) (s:=s6739) job6739 rfl (fun auth => Packet.bind _rule auth ready6739 (g:=core6739) (D:=vol6739) rfl rfl good6739 pass6739))
  (Report.complete (k:=6740) (s:=s6740) job6740 rfl ready6740 end6740)))
  (Report.merge
  (Report.complete (k:=6741) (s:=s6741) job6741 rfl ready6741 end6741)
  (Report.merge
  (Report.done (k:=6742) (s:=s6742) job6742 rfl (fun auth => Packet.bind _rule auth ready6742 (g:=core6742) (D:=vol6742) rfl rfl good6742 pass6742))
  (Report.done (k:=6743) (s:=s6743) job6743 rfl (fun auth => Packet.bind _rule auth ready6743 (g:=core6743) (D:=vol6743) rfl rfl good6743 pass6743)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6744) (s:=s6744) job6744 rfl (fun auth => Packet.bind _rule auth ready6744 (g:=core6744) (D:=vol6744) rfl rfl good6744 pass6744))
  (Report.merge
  (Report.done (k:=6745) (s:=s6745) job6745 rfl (fun auth => Packet.bind _rule auth ready6745 (g:=core6745) (D:=vol6745) rfl rfl good6745 pass6745))
  (Report.done (k:=6746) (s:=s6746) job6746 rfl (fun auth => Packet.bind _rule auth ready6746 (g:=core6746) (D:=vol6746) rfl rfl good6746 pass6746))))
  (Report.merge
  (Report.complete (k:=6747) (s:=s6747) job6747 rfl ready6747 end6747)
  (Report.merge
  (Report.complete (k:=6748) (s:=s6748) job6748 rfl ready6748 end6748)
  (Report.done (k:=6749) (s:=s6749) job6749 rfl (fun auth => Packet.bind _rule auth ready6749 (g:=core6749) (D:=vol6749) rfl rfl good6749 pass6749)))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=6750) (s:=s6750) job6750 rfl ready6750 end6750)
  (Report.merge
  (Report.done (k:=6751) (s:=s6751) job6751 rfl (fun auth => Packet.bind _rule auth ready6751 (g:=core6751) (D:=vol6751) rfl rfl good6751 pass6751))
  (Report.done (k:=6752) (s:=s6752) job6752 rfl (fun auth => Packet.bind _rule auth ready6752 (g:=core6752) (D:=vol6752) rfl rfl good6752 pass6752))))
  (Report.merge
  (Report.complete (k:=6753) (s:=s6753) job6753 rfl ready6753 end6753)
  (Report.merge
  (Report.done (k:=6754) (s:=s6754) job6754 rfl (fun auth => Packet.bind _rule auth ready6754 (g:=core6754) (D:=vol6754) rfl rfl good6754 pass6754))
  (Report.done (k:=6755) (s:=s6755) job6755 rfl (fun auth => Packet.bind _rule auth ready6755 (g:=core6755) (D:=vol6755) rfl rfl good6755 pass6755))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6756) (s:=s6756) job6756 rfl (fun auth => Packet.bind _rule auth ready6756 (g:=core6756) (D:=vol6756) rfl rfl good6756 pass6756))
  (Report.merge
  (Report.done (k:=6757) (s:=s6757) job6757 rfl (fun auth => Packet.bind _rule auth ready6757 (g:=core6757) (D:=vol6757) rfl rfl good6757 pass6757))
  (Report.done (k:=6758) (s:=s6758) job6758 rfl (fun auth => Packet.bind _rule auth ready6758 (g:=core6758) (D:=vol6758) rfl rfl good6758 pass6758))))
  (Report.merge
  (Report.done (k:=6759) (s:=s6759) job6759 rfl (fun auth => Packet.bind _rule auth ready6759 (g:=core6759) (D:=vol6759) rfl rfl good6759 pass6759))
  (Report.merge
  (Report.done (k:=6760) (s:=s6760) job6760 rfl (fun auth => Packet.bind _rule auth ready6760 (g:=core6760) (D:=vol6760) rfl rfl good6760 pass6760))
  (Report.done (k:=6761) (s:=s6761) job6761 rfl (fun _ => star.closed (s:=s6761) 26 (by decide +kernel))))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6762) (s:=s6762) job6762 rfl (fun _ => star.closed (s:=s6762) 26 (by decide +kernel)))
  (Report.merge
  (Report.done (k:=6763) (s:=s6763) job6763 rfl (fun _ => star.closed (s:=s6763) 26 (by decide +kernel)))
  (Report.done (k:=6764) (s:=s6764) job6764 rfl (fun _ => star.closed (s:=s6764) 26 (by decide +kernel)))))
  (Report.merge
  (Report.done (k:=6765) (s:=s6765) job6765 rfl (fun _ => star.closed (s:=s6765) 26 (by decide +kernel)))
  (Report.merge
  (Report.done (k:=6766) (s:=s6766) job6766 rfl (fun _ => star.closed (s:=s6766) 25 (by decide +kernel)))
  (Report.done (k:=6767) (s:=s6767) job6767 rfl (fun _ => star.closed (s:=s6767) 26 (by decide +kernel)))))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6768) (s:=s6768) job6768 rfl (fun _ => star.closed (s:=s6768) 25 (by decide +kernel)))
  (Report.merge
  (Report.done (k:=6769) (s:=s6769) job6769 rfl (fun _ => star.closed (s:=s6769) 25 (by decide +kernel)))
  (Report.done (k:=6770) (s:=s6770) job6770 rfl (fun _ => star.closed (s:=s6770) 0 (by decide +kernel)))))
  (Report.merge
  (Report.done (k:=6771) (s:=s6771) job6771 rfl (fun _ => star.closed (s:=s6771) 25 (by decide +kernel)))
  (Report.merge
  (Report.done (k:=6772) (s:=s6772) job6772 rfl (fun _ => star.closed (s:=s6772) 25 (by decide +kernel)))
  (Report.done (k:=6773) (s:=s6773) job6773 rfl (fun _ => star.closed (s:=s6773) 25 (by decide +kernel))))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6774) (s:=s6774) job6774 rfl (fun _ => star.closed (s:=s6774) 25 (by decide +kernel)))
  (Report.merge
  (Report.done (k:=6775) (s:=s6775) job6775 rfl (fun _ => star.closed (s:=s6775) 25 (by decide +kernel)))
  (Report.done (k:=6776) (s:=s6776) job6776 rfl (fun _ => star.closed (s:=s6776) 26 (by decide +kernel)))))
  (Report.merge
  (Report.done (k:=6777) (s:=s6777) job6777 rfl (fun _ => star.closed (s:=s6777) 26 (by decide +kernel)))
  (Report.merge
  (Report.done (k:=6778) (s:=s6778) job6778 rfl (fun _ => star.closed (s:=s6778) 26 (by decide +kernel)))
  (Report.done (k:=6779) (s:=s6779) job6779 rfl (fun _ => star.closed (s:=s6779) 26 (by decide +kernel)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6780) (s:=s6780) job6780 rfl (fun _ => star.closed (s:=s6780) 26 (by decide +kernel)))
  (Report.merge
  (Report.skip job6781 rfl)
  (Report.complete (k:=6782) (s:=s6782) job6782 rfl ready6782 end6782)))
  (Report.merge
  (Report.skip job6783 rfl)
  (Report.merge
  (Report.complete (k:=6784) (s:=s6784) job6784 rfl ready6784 end6784)
  (Report.complete (k:=6785) (s:=s6785) job6785 rfl ready6785 end6785))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=6786) (s:=s6786) job6786 rfl ready6786 end6786)
  (Report.merge
  (Report.complete (k:=6787) (s:=s6787) job6787 rfl ready6787 end6787)
  (Report.skip job6788 rfl)))
  (Report.merge
  (Report.skip job6789 rfl)
  (Report.merge
  (Report.complete (k:=6790) (s:=s6790) job6790 rfl ready6790 end6790)
  (Report.done (k:=6791) (s:=s6791) job6791 rfl (fun auth => Packet.bind _rule auth ready6791 (g:=core6791) (D:=vol6791) rfl rfl good6791 pass6791)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6792) (s:=s6792) job6792 rfl (fun auth => Packet.bind _rule auth ready6792 (g:=core6792) (D:=vol6792) rfl rfl good6792 pass6792))
  (Report.merge
  (Report.complete (k:=6793) (s:=s6793) job6793 rfl ready6793 end6793)
  (Report.skip job6794 rfl)))
  (Report.merge
  (Report.skip job6795 rfl)
  (Report.merge
  (Report.done (k:=6796) (s:=s6796) job6796 rfl (fun auth => Packet.bind _rule auth ready6796 (g:=core6796) (D:=vol6796) rfl rfl good6796 pass6796))
  (Report.complete (k:=6797) (s:=s6797) job6797 rfl ready6797 end6797))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6798) (s:=s6798) job6798 rfl (fun auth => Packet.bind _rule auth ready6798 (g:=core6798) (D:=vol6798) rfl rfl good6798 pass6798))
  (Report.merge
  (Report.done (k:=6799) (s:=s6799) job6799 rfl (fun auth => Packet.bind _rule auth ready6799 (g:=core6799) (D:=vol6799) rfl rfl good6799 pass6799))
  (Report.done (k:=6800) (s:=s6800) job6800 rfl (fun auth => Packet.bind _rule auth ready6800 (g:=core6800) (D:=vol6800) rfl rfl good6800 pass6800))))
  (Report.merge
  (Report.skip job6801 rfl)
  (Report.merge
  (Report.done (k:=6802) (s:=s6802) job6802 rfl (fun auth => Packet.bind _rule auth ready6802 (g:=core6802) (D:=vol6802) rfl rfl good6802 pass6802))
  (Report.skip job6803 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6804) (s:=s6804) job6804 rfl (fun auth => Packet.bind _rule auth ready6804 (g:=core6804) (D:=vol6804) rfl rfl good6804 pass6804))
  (Report.merge
  (Report.done (k:=6805) (s:=s6805) job6805 rfl (fun auth => Packet.bind _rule auth ready6805 (g:=core6805) (D:=vol6805) rfl rfl good6805 pass6805))
  (Report.done (k:=6806) (s:=s6806) job6806 rfl (fun auth => Packet.bind _rule auth ready6806 (g:=core6806) (D:=vol6806) rfl rfl good6806 pass6806))))
  (Report.merge
  (Report.done (k:=6807) (s:=s6807) job6807 rfl (fun auth => Packet.bind _rule auth ready6807 (g:=core6807) (D:=vol6807) rfl rfl good6807 pass6807))
  (Report.merge
  (Report.done (k:=6808) (s:=s6808) job6808 rfl (fun auth => Packet.bind _rule auth ready6808 (g:=core6808) (D:=vol6808) rfl rfl good6808 pass6808))
  (Report.complete (k:=6809) (s:=s6809) job6809 rfl ready6809 end6809))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6810) (s:=s6810) job6810 rfl (fun auth => Packet.bind _rule auth ready6810 (g:=core6810) (D:=vol6810) rfl rfl good6810 pass6810))
  (Report.merge
  (Report.done (k:=6811) (s:=s6811) job6811 rfl (fun auth => Packet.bind _rule auth ready6811 (g:=core6811) (D:=vol6811) rfl rfl good6811 pass6811))
  (Report.complete (k:=6812) (s:=s6812) job6812 rfl ready6812 end6812)))
  (Report.merge
  (Report.done (k:=6813) (s:=s6813) job6813 rfl (fun auth => Packet.bind _rule auth ready6813 (g:=core6813) (D:=vol6813) rfl rfl good6813 pass6813))
  (Report.merge
  (Report.complete (k:=6814) (s:=s6814) job6814 rfl ready6814 end6814)
  (Report.done (k:=6815) (s:=s6815) job6815 rfl (fun auth => Packet.bind _rule auth ready6815 (g:=core6815) (D:=vol6815) rfl rfl good6815 pass6815)))))))))

end Upper29.Cover.Ends.Fast

namespace Upper29.Cover.Ends.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

noncomputable def report071 (_rule : ShortRule) : Report deck071 :=
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=6816) (s:=s6816) job6816 rfl ready6816 end6816)
  (Report.merge
  (Report.complete (k:=6817) (s:=s6817) job6817 rfl ready6817 end6817)
  (Report.done (k:=6818) (s:=s6818) job6818 rfl (fun auth => Packet.bind _rule auth ready6818 (g:=core6818) (D:=vol6818) rfl rfl good6818 pass6818))))
  (Report.merge
  (Report.done (k:=6819) (s:=s6819) job6819 rfl (fun auth => Packet.bind _rule auth ready6819 (g:=core6819) (D:=vol6819) rfl rfl good6819 pass6819))
  (Report.merge
  (Report.done (k:=6820) (s:=s6820) job6820 rfl (fun auth => Packet.bind _rule auth ready6820 (g:=core6820) (D:=vol6820) rfl rfl good6820 pass6820))
  (Report.done (k:=6821) (s:=s6821) job6821 rfl (fun auth => Packet.bind _rule auth ready6821 (g:=core6821) (D:=vol6821) rfl rfl good6821 pass6821)))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6822) (s:=s6822) job6822 rfl (fun auth => Packet.bind _rule auth ready6822 (g:=core6822) (D:=vol6822) rfl rfl good6822 pass6822))
  (Report.merge
  (Report.done (k:=6823) (s:=s6823) job6823 rfl (fun auth => Packet.bind _rule auth ready6823 (g:=core6823) (D:=vol6823) rfl rfl good6823 pass6823))
  (Report.done (k:=6824) (s:=s6824) job6824 rfl (fun auth => Packet.bind _rule auth ready6824 (g:=core6824) (D:=vol6824) rfl rfl good6824 pass6824))))
  (Report.merge
  (Report.complete (k:=6825) (s:=s6825) job6825 rfl ready6825 end6825)
  (Report.merge
  (Report.done (k:=6826) (s:=s6826) job6826 rfl (fun auth => Packet.bind _rule auth ready6826 (g:=core6826) (D:=vol6826) rfl rfl good6826 pass6826))
  (Report.done (k:=6827) (s:=s6827) job6827 rfl (fun auth => Packet.bind _rule auth ready6827 (g:=core6827) (D:=vol6827) rfl rfl good6827 pass6827))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6828) (s:=s6828) job6828 rfl (fun auth => Packet.bind _rule auth ready6828 (g:=core6828) (D:=vol6828) rfl rfl good6828 pass6828))
  (Report.merge
  (Report.done (k:=6829) (s:=s6829) job6829 rfl (fun auth => Packet.bind _rule auth ready6829 (g:=core6829) (D:=vol6829) rfl rfl good6829 pass6829))
  (Report.done (k:=6830) (s:=s6830) job6830 rfl (fun auth => Packet.bind _rule auth ready6830 (g:=core6830) (D:=vol6830) rfl rfl good6830 pass6830))))
  (Report.merge
  (Report.done (k:=6831) (s:=s6831) job6831 rfl (fun auth => Packet.bind _rule auth ready6831 (g:=core6831) (D:=vol6831) rfl rfl good6831 pass6831))
  (Report.merge
  (Report.done (k:=6832) (s:=s6832) job6832 rfl (fun auth => Packet.bind _rule auth ready6832 (g:=core6832) (D:=vol6832) rfl rfl good6832 pass6832))
  (Report.complete (k:=6833) (s:=s6833) job6833 rfl ready6833 end6833))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=6834) (s:=s6834) job6834 rfl ready6834 end6834)
  (Report.merge
  (Report.complete (k:=6835) (s:=s6835) job6835 rfl ready6835 end6835)
  (Report.done (k:=6836) (s:=s6836) job6836 rfl (fun auth => Packet.bind _rule auth ready6836 (g:=core6836) (D:=vol6836) rfl rfl good6836 pass6836))))
  (Report.merge
  (Report.done (k:=6837) (s:=s6837) job6837 rfl (fun auth => Packet.bind _rule auth ready6837 (g:=core6837) (D:=vol6837) rfl rfl good6837 pass6837))
  (Report.merge
  (Report.done (k:=6838) (s:=s6838) job6838 rfl (fun auth => Packet.bind _rule auth ready6838 (g:=core6838) (D:=vol6838) rfl rfl good6838 pass6838))
  (Report.complete (k:=6839) (s:=s6839) job6839 rfl ready6839 end6839))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.skip job6840 rfl)
  (Report.merge
  (Report.done (k:=6841) (s:=s6841) job6841 rfl (fun auth => Packet.bind _rule auth ready6841 (g:=core6841) (D:=vol6841) rfl rfl good6841 pass6841))
  (Report.done (k:=6842) (s:=s6842) job6842 rfl (fun auth => Packet.bind _rule auth ready6842 (g:=core6842) (D:=vol6842) rfl rfl good6842 pass6842))))
  (Report.merge
  (Report.skip job6843 rfl)
  (Report.merge
  (Report.done (k:=6844) (s:=s6844) job6844 rfl (fun auth => Packet.bind _rule auth ready6844 (g:=core6844) (D:=vol6844) rfl rfl good6844 pass6844))
  (Report.done (k:=6845) (s:=s6845) job6845 rfl (fun auth => Packet.bind _rule auth ready6845 (g:=core6845) (D:=vol6845) rfl rfl good6845 pass6845)))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6846) (s:=s6846) job6846 rfl (fun auth => Packet.bind _rule auth ready6846 (g:=core6846) (D:=vol6846) rfl rfl good6846 pass6846))
  (Report.merge
  (Report.complete (k:=6847) (s:=s6847) job6847 rfl ready6847 end6847)
  (Report.done (k:=6848) (s:=s6848) job6848 rfl (fun auth => Packet.bind _rule auth ready6848 (g:=core6848) (D:=vol6848) rfl rfl good6848 pass6848))))
  (Report.merge
  (Report.skip job6849 rfl)
  (Report.merge
  (Report.done (k:=6850) (s:=s6850) job6850 rfl (fun auth => Packet.bind _rule auth ready6850 (g:=core6850) (D:=vol6850) rfl rfl good6850 pass6850))
  (Report.complete (k:=6851) (s:=s6851) job6851 rfl ready6851 end6851)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6852) (s:=s6852) job6852 rfl (fun auth => Packet.bind _rule auth ready6852 (g:=core6852) (D:=vol6852) rfl rfl good6852 pass6852))
  (Report.merge
  (Report.done (k:=6853) (s:=s6853) job6853 rfl (fun auth => Packet.bind _rule auth ready6853 (g:=core6853) (D:=vol6853) rfl rfl good6853 pass6853))
  (Report.done (k:=6854) (s:=s6854) job6854 rfl (fun auth => Packet.bind _rule auth ready6854 (g:=core6854) (D:=vol6854) rfl rfl good6854 pass6854))))
  (Report.merge
  (Report.done (k:=6855) (s:=s6855) job6855 rfl (fun auth => Packet.bind _rule auth (widen6855 ready6855) (g:=core6855) (D:=vol6855) rfl rfl good6855 pass6855))
  (Report.merge
  (Report.done (k:=6856) (s:=s6856) job6856 rfl (fun auth => Packet.bind _rule auth ready6856 (g:=core6856) (D:=vol6856) rfl rfl good6856 pass6856))
  (Report.done (k:=6857) (s:=s6857) job6857 rfl (fun auth => Packet.bind _rule auth ready6857 (g:=core6857) (D:=vol6857) rfl rfl good6857 pass6857)))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=6858) (s:=s6858) job6858 rfl ready6858 end6858)
  (Report.merge
  (Report.done (k:=6859) (s:=s6859) job6859 rfl (fun auth => Packet.bind _rule auth ready6859 (g:=core6859) (D:=vol6859) rfl rfl good6859 pass6859))
  (Report.skip job6860 rfl)))
  (Report.merge
  (Report.done (k:=6861) (s:=s6861) job6861 rfl (fun auth => Packet.bind _rule auth ready6861 (g:=core6861) (D:=vol6861) rfl rfl good6861 pass6861))
  (Report.merge
  (Report.done (k:=6862) (s:=s6862) job6862 rfl (fun auth => Packet.bind _rule auth ready6862 (g:=core6862) (D:=vol6862) rfl rfl good6862 pass6862))
  (Report.complete (k:=6863) (s:=s6863) job6863 rfl ready6863 end6863)))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6864) (s:=s6864) job6864 rfl (fun auth => Packet.bind _rule auth ready6864 (g:=core6864) (D:=vol6864) rfl rfl good6864 pass6864))
  (Report.merge
  (Report.done (k:=6865) (s:=s6865) job6865 rfl (fun auth => Packet.bind _rule auth ready6865 (g:=core6865) (D:=vol6865) rfl rfl good6865 pass6865))
  (Report.done (k:=6866) (s:=s6866) job6866 rfl (fun auth => Packet.bind _rule auth ready6866 (g:=core6866) (D:=vol6866) rfl rfl good6866 pass6866))))
  (Report.merge
  (Report.complete (k:=6867) (s:=s6867) job6867 rfl ready6867 end6867)
  (Report.merge
  (Report.complete (k:=6868) (s:=s6868) job6868 rfl ready6868 end6868)
  (Report.done (k:=6869) (s:=s6869) job6869 rfl (fun auth => Packet.bind _rule auth ready6869 (g:=core6869) (D:=vol6869) rfl rfl good6869 pass6869)))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6870) (s:=s6870) job6870 rfl (fun auth => Packet.bind _rule auth ready6870 (g:=core6870) (D:=vol6870) rfl rfl good6870 pass6870))
  (Report.merge
  (Report.complete (k:=6871) (s:=s6871) job6871 rfl ready6871 end6871)
  (Report.skip job6872 rfl)))
  (Report.merge
  (Report.complete (k:=6873) (s:=s6873) job6873 rfl ready6873 end6873)
  (Report.merge
  (Report.skip job6874 rfl)
  (Report.skip job6875 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6876) (s:=s6876) job6876 rfl (fun auth => Packet.bind _rule auth ready6876 (g:=core6876) (D:=vol6876) rfl rfl good6876 pass6876))
  (Report.merge
  (Report.done (k:=6877) (s:=s6877) job6877 rfl (fun auth => Packet.bind _rule auth ready6877 (g:=core6877) (D:=vol6877) rfl rfl good6877 pass6877))
  (Report.complete (k:=6878) (s:=s6878) job6878 rfl ready6878 end6878)))
  (Report.merge
  (Report.complete (k:=6879) (s:=s6879) job6879 rfl ready6879 end6879)
  (Report.merge
  (Report.complete (k:=6880) (s:=s6880) job6880 rfl ready6880 end6880)
  (Report.done (k:=6881) (s:=s6881) job6881 rfl (fun auth => Packet.bind _rule auth ready6881 (g:=core6881) (D:=vol6881) rfl rfl good6881 pass6881)))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6882) (s:=s6882) job6882 rfl (fun auth => Packet.bind _rule auth ready6882 (g:=core6882) (D:=vol6882) rfl rfl good6882 pass6882))
  (Report.merge
  (Report.complete (k:=6883) (s:=s6883) job6883 rfl ready6883 end6883)
  (Report.done (k:=6884) (s:=s6884) job6884 rfl (fun auth => Packet.bind _rule auth ready6884 (g:=core6884) (D:=vol6884) rfl rfl good6884 pass6884))))
  (Report.merge
  (Report.skip job6885 rfl)
  (Report.merge
  (Report.done (k:=6886) (s:=s6886) job6886 rfl (fun auth => Packet.bind _rule auth ready6886 (g:=core6886) (D:=vol6886) rfl rfl good6886 pass6886))
  (Report.complete (k:=6887) (s:=s6887) job6887 rfl ready6887 end6887))))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.complete (k:=6888) (s:=s6888) job6888 rfl ready6888 end6888)
  (Report.merge
  (Report.done (k:=6889) (s:=s6889) job6889 rfl (fun auth => Packet.bind _rule auth ready6889 (g:=core6889) (D:=vol6889) rfl rfl good6889 pass6889))
  (Report.complete (k:=6890) (s:=s6890) job6890 rfl ready6890 end6890)))
  (Report.merge
  (Report.done (k:=6891) (s:=s6891) job6891 rfl (fun auth => Packet.bind _rule auth ready6891 (g:=core6891) (D:=vol6891) rfl rfl good6891 pass6891))
  (Report.merge
  (Report.skip job6892 rfl)
  (Report.done (k:=6893) (s:=s6893) job6893 rfl (fun auth => Packet.bind _rule auth ready6893 (g:=core6893) (D:=vol6893) rfl rfl good6893 pass6893)))))
  (Report.merge
  (Report.merge
  (Report.done (k:=6894) (s:=s6894) job6894 rfl (fun auth => Packet.bind _rule auth ready6894 (g:=core6894) (D:=vol6894) rfl rfl good6894 pass6894))
  (Report.merge
  (Report.complete (k:=6895) (s:=s6895) job6895 rfl ready6895 end6895)
  (Report.done (k:=6896) (s:=s6896) job6896 rfl (fun auth => Packet.bind _rule auth ready6896 (g:=core6896) (D:=vol6896) rfl rfl good6896 pass6896))))
  (Report.merge
  (Report.complete (k:=6897) (s:=s6897) job6897 rfl ready6897 end6897)
  (Report.merge
  (Report.complete (k:=6898) (s:=s6898) job6898 rfl ready6898 end6898)
  (Report.skip job6899 rfl)))))
  (Report.merge
  (Report.merge
  (Report.merge
  (Report.done (k:=6900) (s:=s6900) job6900 rfl (fun auth => Packet.bind _rule auth ready6900 (g:=core6900) (D:=vol6900) rfl rfl good6900 pass6900))
  (Report.merge
  (Report.skip job6901 rfl)
  (Report.done (k:=6902) (s:=s6902) job6902 rfl (fun auth => Packet.bind _rule auth ready6902 (g:=core6902) (D:=vol6902) rfl rfl good6902 pass6902))))
  (Report.merge
  (Report.done (k:=6903) (s:=s6903) job6903 rfl (fun auth => Packet.bind _rule auth ready6903 (g:=core6903) (D:=vol6903) rfl rfl good6903 pass6903))
  (Report.merge
  (Report.done (k:=6904) (s:=s6904) job6904 rfl (fun auth => Packet.bind _rule auth ready6904 (g:=core6904) (D:=vol6904) rfl rfl good6904 pass6904))
  (Report.complete (k:=6905) (s:=s6905) job6905 rfl ready6905 end6905))))
  (Report.merge
  (Report.merge
  (Report.complete (k:=6906) (s:=s6906) job6906 rfl ready6906 end6906)
  (Report.merge
  (Report.done (k:=6907) (s:=s6907) job6907 rfl (fun auth => Packet.bind _rule auth ready6907 (g:=core6907) (D:=vol6907) rfl rfl good6907 pass6907))
  (Report.done (k:=6908) (s:=s6908) job6908 rfl (fun auth => Packet.bind _rule auth ready6908 (g:=core6908) (D:=vol6908) rfl rfl good6908 pass6908))))
  (Report.merge
  (Report.done (k:=6909) (s:=s6909) job6909 rfl (fun auth => Packet.bind _rule auth ready6909 (g:=core6909) (D:=vol6909) rfl rfl good6909 pass6909))
  (Report.merge
  (Report.done (k:=6910) (s:=s6910) job6910 rfl (fun auth => Packet.bind _rule auth ready6910 (g:=core6910) (D:=vol6910) rfl rfl good6910 pass6910))
  (Report.done (k:=6911) (s:=s6911) job6911 rfl (fun auth => Packet.bind _rule auth ready6911 (g:=core6911) (D:=vol6911) rfl rfl good6911 pass6911)))))))))

end Upper29.Cover.Ends.Fast
