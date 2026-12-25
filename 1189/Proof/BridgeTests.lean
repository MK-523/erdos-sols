import Bridge
open HitFrontier

#guard test {2,3,4,6,12}
#guard !test {2,3,4,6}
#guard !test {2,3,4,6,8,12}
#guard test {2,4,6,8,12,24}
#guard leastModulus 5 == 12
#guard leastModulus 6 == 24
