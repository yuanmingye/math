import Inaba13.Closing
import Inaba13.Checks.M00
import Inaba13.Checks.M01
import Inaba13.Checks.M02
import Inaba13.Checks.M03
import Inaba13.Checks.M04
import Inaba13.Checks.M05
import Inaba13.Checks.M06
import Inaba13.Checks.M07
import Inaba13.Checks.M08
import Inaba13.Checks.M09
import Inaba13.Checks.M16
import Inaba13.Checks.M18
import Inaba13.Checks.M20
import Inaba13.Checks.M19
import Inaba13.Checks.M17
import Inaba13.Checks.M10
import Inaba13.Checks.M11
import Inaba13.Checks.M12
import Inaba13.Checks.M13
import Inaba13.Checks.M14
import Inaba13.Checks.M15
import Inaba13.Checks.M21
import Inaba13.Checks.M22
import Inaba13.Checks.M23
import Inaba13.Checks.M24
import Inaba13.Checks.M25
import Inaba13.Checks.M26
import Inaba13.Checks.M27
import Inaba13.Checks.M28
import Inaba13.Checks.M29
import Inaba13.Checks.M30
import Inaba13.Checks.M31
import Inaba13.Checks.M32
import Inaba13.Checks.M33
import Inaba13.Checks.M34
import Inaba13.Checks.M35
import Inaba13.Checks.M36
import Inaba13.Checks.M37
import Inaba13.Checks.M38
import Inaba13.Checks.M39
import Inaba13.Checks.M40
import Inaba13.Checks.M41
import Inaba13.Checks.M42
import Inaba13.Checks.M43
import Inaba13.Checks.M44
import Inaba13.Checks.M45
import Inaba13.Checks.M46
import Inaba13.Checks.M47

/-! Every proof term here supplies a table, the two rounded direction
vectors, and the complete finite sum certificate for that interval. -/
namespace Inaba13.Fast
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

theorem done0 : Done job0 := fun ha =>
  Schedule.from_check (a := job0) ha weights0_valid rays54 sums0

theorem done1 : Done job1 := fun ha =>
  Schedule.from_check (a := job1) ha weights0_valid rays108 sums1

theorem done2 : Done job2 := fun ha =>
  Schedule.from_check (a := job2) ha weights0_valid rays162 sums2

theorem done3 : Done job3 := fun ha =>
  Schedule.from_check (a := job3) ha weights0_valid rays216 sums3

theorem done4 : Done job4 := fun ha =>
  Schedule.from_check (a := job4) ha weights0_valid rays270 sums4

theorem done5 : Done job5 := fun ha =>
  Schedule.from_check (a := job5) ha weights0_valid rays310 sums5

theorem done6 : Done job6 := fun ha =>
  Schedule.from_check (a := job6) ha weights0_valid rays391 sums6

theorem done7 : Done job7 := fun ha =>
  Schedule.from_check (a := job7) ha weights0_valid rays415 sums7

theorem done8 : Done job8 := fun ha =>
  Schedule.from_check (a := job8) ha weights0_valid rays485 sums8

theorem done9 : Done job9 := fun ha =>
  Schedule.from_check (a := job9) ha weights0_valid rays530 sums9

theorem done16 : Done job16 := fun ha =>
  Schedule.from_check (a := job16) ha weights0_valid rays538 sums16

theorem done18 : Done job18 := fun ha =>
  Schedule.from_check (a := job18) ha weights1_valid rays1030 sums18

theorem done20 : Done job20 := fun ha =>
  Schedule.from_check (a := job20) ha weights2_valid rays1201 sums20

theorem done19 : Done job19 := fun ha =>
  Schedule.from_check (a := job19) ha weights1_valid rays1035 sums19

theorem done17 : Done job17 := fun ha =>
  Schedule.from_check (a := job17) ha weights0_valid rays547 sums17

theorem done10 : Done job10 := fun ha =>
  Schedule.from_check (a := job10) ha weights0_valid rays619 sums10

theorem done11 : Done job11 := fun ha =>
  Schedule.from_check (a := job11) ha weights0_valid rays700 sums11

theorem done12 : Done job12 := fun ha =>
  Schedule.from_check (a := job12) ha weights0_valid rays781 sums12

theorem done13 : Done job13 := fun ha =>
  Schedule.from_check (a := job13) ha weights0_valid rays888 sums13

theorem done14 : Done job14 := fun ha =>
  Schedule.from_check (a := job14) ha weights0_valid rays996 sums14

theorem done15 : Done job15 := fun ha =>
  Schedule.from_check (a := job15) ha weights0_valid rays1093 sums15

theorem done21 : Done job21 := fun ha =>
  Schedule.from_check (a := job21) ha weights3_valid rays460 sums21

theorem done22 : Done job22 := fun ha =>
  Schedule.from_check (a := job22) ha weights3_valid rays506 sums22

theorem done23 : Done job23 := fun ha =>
  Schedule.from_check (a := job23) ha weights3_valid rays552 sums23

theorem done24 : Done job24 := fun ha =>
  Schedule.from_check (a := job24) ha weights3_valid rays644 sums24

theorem done25 : Done job25 := fun ha =>
  Schedule.from_check (a := job25) ha weights3_valid rays736 sums25

theorem done26 : Done job26 := fun ha =>
  Schedule.from_check (a := job26) ha weights3_valid rays828 sums26

theorem done27 : Done job27 := fun ha =>
  Schedule.from_check (a := job27) ha weights3_valid rays920 sums27

theorem done28 : Done job28 := fun ha =>
  Schedule.from_check (a := job28) ha weights3_valid rays1012 sums28

theorem done29 : Done job29 := fun ha =>
  Schedule.from_check (a := job29) ha weights3_valid rays1150 sums29

theorem done30 : Done job30 := fun ha =>
  Schedule.from_check (a := job30) ha weights4_valid rays569 sums30

theorem done31 : Done job31 := fun ha =>
  Schedule.from_check (a := job31) ha weights4_valid rays651 sums31

theorem done32 : Done job32 := fun ha =>
  Schedule.from_check (a := job32) ha weights4_valid rays732 sums32

theorem done33 : Done job33 := fun ha =>
  Schedule.from_check (a := job33) ha weights4_valid rays813 sums33

theorem done34 : Done job34 := fun ha =>
  Schedule.from_check (a := job34) ha weights4_valid rays894 sums34

theorem done35 : Done job35 := fun ha =>
  Schedule.from_check (a := job35) ha weights4_valid rays976 sums35

theorem done36 : Done job36 := fun ha =>
  Schedule.from_check (a := job36) ha weights4_valid rays1057 sums36

theorem done37 : Done job37 := fun ha =>
  Schedule.from_check (a := job37) ha weights4_valid rays1138 sums37

theorem done38 : Done job38 := fun ha =>
  Schedule.from_check (a := job38) ha weights4_valid rays1219 sums38

theorem done39 : Done job39 := fun ha =>
  Schedule.from_check (a := job39) ha weights4_valid rays1301 sums39

theorem done40 : Done job40 := fun ha =>
  Schedule.from_check (a := job40) ha weights4_valid rays1382 sums40

theorem done41 : Done job41 := fun ha =>
  Schedule.from_check (a := job41) ha weights4_valid rays1463 sums41

theorem done42 : Done job42 := fun ha =>
  Schedule.from_check (a := job42) ha weights4_valid rays1545 sums42

theorem done43 : Done job43 := fun ha =>
  Schedule.from_check (a := job43) ha weights4_valid rays1626 sums43

theorem done44 : Done job44 := fun ha =>
  Schedule.from_check (a := job44) ha weights4_valid rays1707 sums44

theorem done45 : Done job45 := fun ha =>
  Schedule.from_check (a := job45) ha weights4_valid rays1788 sums45

theorem done46 : Done job46 := fun ha =>
  Schedule.from_check (a := job46) ha weights4_valid rays1870 sums46

theorem done47 : Done job47 := fun ha =>
  Schedule.from_check (a := job47) ha weights4_valid rays1951 sums47

/-- All radii in the continuous interval, including the critical band. -/
theorem all_radii : Wide.Estimate :=
  close done0 done1 done2 done3 done4 done5 done6 done7 done8 done9 done16 done18 done20 done19
    done17 done10 done11 done12 done13 done14 done15 done21 done22 done23 done24 done25 done26
    done27 done28 done29 done30 done31 done32 done33 done34 done35 done36 done37 done38 done39
    done40 done41 done42 done43 done44 done45 done46 done47

end Inaba13.Fast
