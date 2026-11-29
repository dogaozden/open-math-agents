import OMAReductions.R_mse_1348354_R1
import Mathlib


/-! The finite range `≤ 150`, case by case with explicit witnesses (primality by `norm_num`). -/

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_mse_1348354_R1.H1 := by
  intro n m hN h
  interval_cases n
  · exfalso
    rw [show Nat.factorial 0 + 1 = 2 by decide +kernel] at h
    have hm : m ≤ 2 := by nlinarith
    interval_cases m <;> omega
  · exfalso
    rw [show Nat.factorial 1 + 1 = 2 by decide +kernel] at h
    have hm : m ≤ 2 := by nlinarith
    interval_cases m <;> omega
  · exfalso
    rw [show Nat.factorial 2 + 1 = 3 by decide +kernel] at h
    have hm : m ≤ 2 := by nlinarith
    interval_cases m <;> omega
  · exfalso
    rw [show Nat.factorial 3 + 1 = 7 by decide +kernel] at h
    have hm : m ≤ 3 := by nlinarith
    interval_cases m <;> omega
  · decide
  · decide
  · exfalso
    rw [show Nat.factorial 6 + 1 = 721 by decide +kernel] at h
    rcases Nat.lt_or_ge m 27 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · decide
  · exfalso
    rw [show Nat.factorial 8 + 1 = 40321 by decide +kernel] at h
    rcases Nat.lt_or_ge m 201 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 9 + 1 = 362881 by decide +kernel] at h
    rcases Nat.lt_or_ge m 603 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 10 + 1 = 3628801 by decide +kernel] at h
    rcases Nat.lt_or_ge m 1905 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 11 + 1 = 39916801 by decide +kernel] at h
    rcases Nat.lt_or_ge m 6318 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 12 + 1 = 479001601 by decide +kernel] at h
    rcases Nat.lt_or_ge m 21887 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 13 + 1 = 6227020801 by decide +kernel] at h
    rcases Nat.lt_or_ge m 78912 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 14 + 1 = 87178291201 by decide +kernel] at h
    rcases Nat.lt_or_ge m 295260 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 15 + 1 = 1307674368001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 1143536 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 16 + 1 = 20922789888001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 4574144 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 17 + 1 = 355687428096001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 18859678 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 18 + 1 = 6402373705728001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 80014835 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 19 + 1 = 121645100408832001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 348776577 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 20 + 1 = 2432902008176640001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 1559776269 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 21 + 1 = 51090942171709440001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 7147792819 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 22 + 1 = 1124000727777607680001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 33526120083 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 23 + 1 = 25852016738884976640001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 160785623546 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 24 + 1 = 620448401733239439360001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 787685471323 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 25 + 1 = 15511210043330985984000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 3938427356615 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 26 + 1 = 403291461126605635584000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 20082117944246 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 27 + 1 = 10888869450418352160768000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 104349745809074 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 28 + 1 = 304888344611713860501504000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 552166953567229 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 29 + 1 = 8841761993739701954543616000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 2973510046012911 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 30 + 1 = 265252859812191058636308480000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 16286585271694956 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 31 + 1 = 8222838654177922817725562880000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 90679869067935486 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 32 + 1 = 263130836933693530167218012160000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 512962802680363492 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 33 + 1 = 8683317618811886495518194401280000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 2946746955341073479 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 34 + 1 = 295232799039604140847618609643520000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 17182339742875652407 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 35 + 1 = 10333147966386144929666651337523200000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 101652092779175702172 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 36 + 1 = 371993326789901217467999448150835200000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 609912556675054213028 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 37 + 1 = 13763753091226345046315979581580902400000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 3709953246501409085691 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 38 + 1 = 523022617466601111760007224100074291200000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 22869687743093501007952 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 39 + 1 = 20397882081197443358640281739902897356800000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 142821154179615294686594 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 40 + 1 = 815915283247897734345611269596115894272000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 903280290523322408635611 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 41 + 1 = 33452526613163807108170062053440751665152000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 5783815921445270815783610 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 42 + 1 = 1405006117752879898543142606244511569936384000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 37483411234209726053065806 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 43 + 1 = 60415263063373835637355132068513997507264512000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 245795164849461258960674063 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 44 + 1 = 2658271574788448768043625811014615890319638528000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 1630420674178430788228519564 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 45 + 1 = 119622220865480194561963161495657715064383733760000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 10937194378152021970306618008 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 46 + 1 = 5502622159812088949850305428800254892961651752960000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 74179661362209580727623742160 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 47 + 1 = 258623241511168180642964355153611979969197632389120000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 508550136674023695658451670186 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 48 + 1 = 12413915592536072670862289047373375038521486354677760000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 3523338699662022653505900576722 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 49 + 1 = 608281864034267560872252163321295376887552831379210240000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 24663370897634158574541304037051 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 50 + 1 = 30414093201713378043612608166064768844377641568960512000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 174396368086360611696209329639025 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 51 + 1 = 1551118753287382280224243016469303211063259720016986112000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 1245439180886558699493562057691805 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 52 + 1 = 80658175170943878571660636856403766975289505440883277824000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 8980989654316715588967781706572077 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 53 + 1 = 4274883284060025564298013753389399649690343788366813724672000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 65382591597917144387816492317568178 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 54 + 1 = 230843697339241380472092742683027581083278564571807941132288000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 480461962427038942460267525096444475 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 55 + 1 = 12696403353658275925965100847566516959580321051449436762275840000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 3563201278858419461033351267854721465 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 56 + 1 = 710998587804863451854045647463724949736497978881168458687447040000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 26664556771205919519070097139612996001 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 57 + 1 = 40526919504877216755680601905432322134980384796226602145184481280000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 201312988912482288333668455069536465758 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 58 + 1 = 2350561331282878571829474910515074683828862318181142924420699914240000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 1533154046820761769413164705689608744378 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 59 + 1 = 138683118545689835737939019720389406345902876772687432540821294940160000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 11776379687564843276211019969710858039010 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 60 + 1 = 8320987112741390144276341183223364380754172606361245952449277696409600000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 91219444817107882594696857529818207676199 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 61 + 1 = 507580213877224798800856812176625227226004528988036003099405939480985600000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 712446639319201784948673912308403605115343 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 62 + 1 = 31469973260387937525653122354950764088012280797258232192163168247821107200000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 5609810447812647575362248801595614968784559 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 63 + 1 = 1982608315404440064116146708361898137544773690227268628106279599612729753600000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 44526490041372451122965980435912297622389066 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 64 + 1 = 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 356211920330979608983727843487298380979112524 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 65 + 1 = 8247650592082470666723170306785496252186258551345437492922123134388955774976000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 2871872314724746021942727901945240734448707787 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 66 + 1 = 544344939077443064003729240247842752644293064388798874532860126869671081148416000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 23331200978034608323876057832648816217523382536 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 67 + 1 = 36471110918188685288249859096605464427167635314049524593701628500267962436943872000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 190974110596668796970008672429388554580114244206 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 68 + 1 = 2480035542436830599600990418569171581047399201355367672371710738018221445712183296000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 1574812859496908794403637793960093262759360945120 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 69 + 1 = 171122452428141311372468338881272839092270544893520369393648040923257279754140647424000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 13081378078327271990661335578798848847474255303827 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 70 + 1 = 11978571669969891796072783721689098736458938142546425857555362864628009582789845319680000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 109446661301155695857080695109221322834464193656742 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 71 + 1 = 850478588567862317521167644239926010288584608120796235886430763388588680378079017697280000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 922213960297642814598347871007016379244405330655251 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 72 + 1 = 61234458376886086861524070385274672740778091784697328983823014963978384987221689274204160000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 7825244940376376925358096892704591704511772131306816 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 73 + 1 = 4470115461512684340891257138125051110076800700282905015819080092370422104067183317016903680000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 66858922078602825324590583356376523422703411874063527 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 74 + 1 = 330788544151938641225953028221253782145683251820934971170611926835411235700971565459250872320000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 575142194723999224356836312510183507170717503745407530 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 75 + 1 = 24809140811395398091946477116594033660926243886570122837795894512655842677572867409443815424000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 4980877514193196669713282991946078429827937232372941868 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 76 + 1 = 1885494701666050254987932260861146558230394535379329335672487982961844043495537923117729972224000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 43422283469044442400520987277954690033900570230313299934 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 77 + 1 = 145183092028285869634070784086308284983740379224208358846781574688061991349156420080065207861248000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 381028991060110634246276414878912279469899189376847948138 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 78 + 1 = 11324281178206297831457521158732046228731749579488251990048962825668835325234200766245086213177344000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 3365156932181068109459677272856044111292549448241189337344 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 79 + 1 = 894618213078297528685144171539831652069808216779571907213868063227837990693501860533361810841010176000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 29910169058002623210200515287548862104836069367192860122493 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 80 + 1 = 71569457046263802294811533723186532165584657342365752577109445058227039255480148842668944867280814080000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 267524684928818862621490012042605003730753817304274266583375 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 81 + 1 = 5797126020747367985879734231578109105412357244731625958745865049716390179693892056256184534249745940480000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 2407722164359369763593410108383445033576784355738468399250369 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 82 + 1 = 475364333701284174842138206989404946643813294067993328617160934076743994734899148613007131808479167119360000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 21802851503903891305843592056331800458090082265244558375673042 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 83 + 1 = 39455239697206586511897471180120610571436503407643446275224357528369751562996629334879591940103770870906880000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 198633430462262788036763464177703883166690275063913206990548482 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 84 + 1 = 3314240134565353266999387579130131288000666286242049487118846032383059131291716864129885722968716753156177920000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 1820505461284132832359203813645046756110583331925714370170257093 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 85 + 1 = 281710411438055027694947944226061159480056634330574206405101912752560026159795933451040286452340924018275123200000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 16784231035053557904028966906346483792025484094796637394973403971 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 86 + 1 = 24227095383672732381765523203441259715284870552429381750838764496720162249742450276789464634901319465571660595200000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 155650555359345674201535001388480503193835670087005087695666582900 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 87 + 1 = 2107757298379527717213600518699389595229783738061356212322972511214654115727593174080683423236414793504734471782400000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 1451811729660401840498379775717372701145990271033308799231637667602 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 88 + 1 = 185482642257398439114796845645546284380220968949399346684421580986889562184028199319100141244804501828416633516851200000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 13619201234191322393627253212934023042404388731461906952430812397995 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 89 + 1 = 16507955160908461081216919262453619309839666236496541854913520707833171034378509739399912570787600662729080382999756800000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 128483287477042947436606854413089420338280480054241478815100633956559 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 90 + 1 = 1485715964481761497309522733620825737885569961284688766942216863704985393094065876545992131370884059645617234469978112000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 1218899489080933816973227253068021382231629321448981884930371490328690 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 91 + 1 = 135200152767840296255166568759495142147586866476906677791741734597153670771559994765685283954750449427751168336768008192000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 11627560052213890684239693812535151882288553865765313903995958273943587 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 92 + 1 = 12438414054641307255475324325873553077577991715875414356840239582938137710983519518443046123837041347353107486982656753664000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 111527638075238136262755547542307772029800712447380847367329167783382105 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 93 + 1 = 1156772507081641574759205162306240436214753229576413535186142281213246807121467315215203289516844845303838996289387078090752000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 1075533591796017115343430456551200439746548977577162936545074776552498755 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 94 + 1 = 108736615665674308027365285256786601004186803580182872307497374434045199869417927630229109214583415458560865651202385340530688000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 10427685057848376925507942191442630012584828624363222101172323570579332600 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 95 + 1 = 10329978488239059262599702099394727095397746340117372869212250571234293987594703124871765375385424468563282236864226607350415360000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 101636501751285493870798488028947073709983082260934656117721845292980988581 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 96 + 1 = 991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 995830274128553338795685900500337369492022050359737013283228306377142743140 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 97 + 1 = 96192759682482119853328425949563698712343813919172976158104477319333745612481875498805879175589072651261284189679678167647067832320000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 9807790764615756210934052418079289148346460527555220609613824741800936687335 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 98 + 1 = 9426890448883247745626185743057242473809693764078951663494238777294707070023223798882976159207729119823605850588608460429412647567360000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 97092175013660332284448160034192795594426266264944604365617979012105653222057 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 99 + 1 = 933262154439441526816992388562667004907159682643816214685929638952175999932299156089414639761565182862536979208272237582511852109168640000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 966054943799492973133000870362309068674974070396662776244736194062917963496763 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 100 + 1 = 93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 9660549437994929731330008703623090686749740703966627762447361940629179634967624 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 101 + 1 = 9425947759838359420851623124482936749562312794702543768327889353416977599316221476503087861591808346911623490003549599583369706302603264000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 97087320283538361860527309219842556706614048406497393159303888737041105661341887 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 102 + 1 = 961446671503512660926865558697259548455355905059659464369444714048531715130254590603314961882364451384985595980362059157503710042865532928000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 980533870655936423948625541326149462775640364901662691744776797397063645922018559 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 103 + 1 = 99029007164861804075467152545817733490901658221144924830052805546998766658416222832141441073883538492653516385977292093222882134415149891584000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 9951331929187258502732236960185323062286269196016882430577798916700031964531492842 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 104 + 1 = 10299016745145627623848583864765044283053772454999072182325491776887871732475287174542709871683888003235965704141638377695179741979175588724736000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 101484071386329527885209097242248445236636861390059750092770501250120539741035912276 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 105 + 1 = 1081396758240290900504101305800329649720646107774902579144176636573226531909905153326984536526808240339776398934872029657993872907813436816097280000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 1039902283024847917130442479668355681880681037149513624575745076720460749316250325719 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 106 + 1 = 114628056373470835453434738414834942870388487424139673389282723476762012382449946252660360871841673476016298287096435143747350528228224302506311680000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 10706449288791818466268336278478032542357250736600016133856467330324429824323778312633 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 107 + 1 = 12265202031961379393517517010387338887131568154382945052653251412013535324922144249034658613287059061933743916719318560380966506520420000368175349760000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 110748372592834877256996271322478239333596957884433122790811629506376644324689283182594 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 108 + 1 = 1324641819451828974499891837121832599810209360673358065686551152497461815091591578895743130235002378688844343005686404521144382704205360039762937774080000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 1150930849118151396203444749571140056142251512738730748889046422484306994948185555067063 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 109 + 1 = 144385958320249358220488210246279753379312820313396029159834075622223337844983482099636001195615259277084033387619818092804737714758384244334160217374720000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 12016070835354182374265387937522069627669489723001090285796577272391092565383658077767526 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 110 + 1 = 15882455415227429404253703127090772871724410234473563207581748318444567162948183030959960131517678520479243672638179990208521148623422266876757623911219200000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 126025614123587707293295876079117512537385342131235696615275004912895251195083773777278714 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 111 + 1 = 1762952551090244663872161047107075788761409536026565516041574063347346955087248316436555574598462315773196047662837978913145847497199871623320096254145331200000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 1327762234396747957102518441431304475318248542810307723245281586507737091174592866966317022 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 112 + 1 = 197450685722107402353682037275992488341277868034975337796656295094902858969771811440894224355027779366597957338237853638272334919686385621811850780464277094400000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 14051714689748984593623962505239079868348052594780832925663847484470244491394851109614402125 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 113 + 1 = 22311927486598136465966070212187151182564399087952213171022161345724023063584214692821047352118139068425569179220877461124773845924561575264739138192463311667200000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 149371776070977131787360943527332592927665828376130329195744662120431138890413125151274108026 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 114 + 1 = 2543559733472187557120132004189335234812341496026552301496526393412538629248600474981599398141467853800514886431180030568224218435400019580180261753940817530060800000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 1594854141754720953366019534553668567051878399708964981408759120209126426332307816057926729279 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 115 + 1 = 292509369349301569068815180481773552003419272043053514672100535242441942363589054622883930786268803187059211939585703515345785120071002251720730101703194015956992000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 17102905289724946876810411380732062891250259623212799140339105513258487281478468744088870539837 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 116 + 1 = 33931086844518982011982560935885732032396635556994207701963662088123265314176330336254535971207181169698868584991941607780111073928236261199604691797570505851011072000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 184203927331962664677022195613714175289873806750604681693578915410549137313659497763356116645157 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 117 + 1 = 3969937160808720895401959629498630647790406360168322301129748464310422041758630649341780708631240196854767624444057168110272995649603642560353748940315749184568295424000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 1992470115411701951733529798121321620988521552635057139913674325787109866466242825099576545023807 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 118 + 1 = 468452584975429065657431236280838416439267950499862031533310318788629800927518416622330123618486343228862579684398745837012213486653229822121742374957258403779058860032000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 21643765498993678240886932377778118080730791109571219221465841941270509626237168436808252299687105 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 119 + 1 = 55745857612076058813234317117419771556272886109483581752463927935846946310374691578057284710599874844234646982443450754604453404911734348832487342619913750049708004343808000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 236105606905206846282664890558362403647951978515981481952412322048434952117837438819546766063940585 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 120 + 1 = 6689502913449127057588118054090372586752746333138029810295671352301633557244962989366874165271984981308157637893214090552534408589408121859898481114389650005964960521256960000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 2586407337108586045310991770677553531245102834944805618026162911581903627374073073000747058630903972 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 121 + 1 = 809429852527344373968162284544935082997082306309701607045776233628497660426640521713391773997910182738287074185078904956856663439318382745047716214841147650721760223072092160000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 28450480708194446498420909477453088843696131184392861798287792027400939901114803803008217644939943685 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 122 + 1 = 98750442008336013624115798714482080125644041369783596059584700502676714572050143649033796427745042294071023050579626404736512939596842694895821378210620013388054747214795243520000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 314245830534529150853639626024900715446450496615794609384389709639185275103382116559145270275525398122 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 123 + 1 = 12146304367025329675766243241881295855454217088483382315328918161829235892362167668831156960612640202170735835221294047782591091570411651472186029519906261646730733907419814952960000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 3485154855530142677187466320446441357981127778882352371947192897165646416292211396888877799429663403920 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 124 + 1 = 1506141741511140879795014161993280686076322918971939407100785852066825250652908790935063463115967385069171243567440461925041295354731044782551067660468376444194611004520057054167040000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 38809042007129483893781565406865620834798797710240359699213981355783156401686990286633697030906986434923 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 125 + 1 = 188267717688892609974376770249160085759540364871492425887598231508353156331613598866882932889495923133646405445930057740630161919341380597818883457558547055524326375565007131770880000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 433898280347932019750481702625682793859075389113838895819077693640544086702009849212692471607705240138023 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 126 + 1 = 23721732428800468856771473051394170805702085973808045661837377170052497697783313457227249544076486314839447086187187275319400401837013955325179315652376928996065123321190898603130880000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 4870496117317050983460516300138638445936066639921665763111864864036446435669658599725141682550247577916339 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 127 + 1 = 3012660018457659544809977077527059692324164918673621799053346900596667207618480809067860692097713761984609779945772783965563851033300772326297773087851869982500270661791244122597621760000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 54887703709097355030423828870959689537912082325570463956237729988887076289282989288176887203138202686949857 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 128 + 1 = 385620482362580421735677065923463640617493109590223590278828403276373402575165543560686168588507361534030051833058916347592172932262498857766114955245039357760034644709279247692495585280000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 620983479943372102050500882162988260350351194250463657930138001878476335551284905635722956448403671923272108 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 129 + 1 = 49745042224772874403902341504126809639656611137138843145968864022652168932196355119328515747917449637889876686464600208839390308261862352651828829226610077151044469167497022952331930501120000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 7053016533709025299147106410823449994087596725083025726973329408654878990302885536026379940569044048063893446 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 130 + 1 = 6466855489220473672507304395536485253155359447828049608975952322944781961185526165512707047229268452925683969240398027149120740074042105844737747799459310029635780991774612983803150965145600000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 80416761245529365527558583584154874873680620857944080101802405531450793299978593077470566506891983141786013457 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 131 + 1 = 847158069087882051098456875815279568163352087665474498775849754305766436915303927682164623187034167333264599970492141556534816949699515865660644961729169613882287309922474300878212776434073600000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 920411901861271050295051027235109192713260449490524894719849952957721563028226802209569651348762810430819566656 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 132 + 1 = 111824865119600430744996307607616902997562475571842633838412167568361169672820118454045730260688510087990927196104962685462595837360336094267205134948250389032461924909766607715924086489297715200000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 10574727661722567063350219192305795274610739722873029027064410422448881379480321569656480996441145916379536351533 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 133 + 1 = 14872707060906857289084508911813048098675809251055070300508818286592035566485075754388082124671571841702793317081960037166525246368924700537538282948117301741317436012998958826217903503076596121600000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 121953708680412246366972638116354683210692919041731538335203296601774788492007266000185472804948064523527708686364 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 134 + 1 = 1992942746161518876737324194182948445222558439641379420268181650403332765909000151088003004705990626788174304488982644980314383013435909872030129915047718433336536425741860482713199069412263880294400000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 1411716241374844733261383376026893350927793956180091378216941282577143578644654477019631090239086591879244668169947 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 135 + 1 = 269047270731805048359538766214698040105045389351586221736204522804449923397715020396880405635308734616403531106012657072342441706813847832724067538531441988500432417475151165166281874370655623839744000000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 16402660477245910742400301105783541143311316441035185234164439875286353894417922378067569712581067640206608755635391 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 136 + 1 = 36590428819525486576897272205198933454286172951815726156123815101405189582089242773975735166401987907830880230417721361838572072126683305250473185240276110436058808776620558462614334914409164842205184000000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 191286248380602327544317614701311153829489188058551938933232891978200393441706467817780853408389322225233074235305622 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 137 + 1 = 5012888748274991661034926292112253883237205694398754483388962668892510972746226260034675717797072343372830591567227826571884373881355612819314826377917827129740056802397016509378163883274055583382110208000000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 2238948134342328096314386925093911468024426305814106970632478024237274821221382019803795248797939114480986183789934920 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 138 + 1 = 691778647261948849222819828311491035886734385827028118707676848307166514238979223884785249055995983385450621636277440066920043595627074569065446040152660143904127838730788278294186615891819670506731208704000000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 26301685255168514566877540394174280275650359902111021706369915671965828989969065685640608344396557858026843807441046916 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 139 + 1 = 96157231969410890041971956135297253988256079629956908500367081914696145479218112119985149618783441690577636407442564169301886059792163365100096999581219760002673769583579570682891939608962934200435638009856000000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 310092295888515892103206668865055255699981302077534368600155843030927279835722383750028506599529595435985925743636819745 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 140 + 1 = 13462012475717524605876073858941615558355851148193967190051391468057460367090535696797920946629681836680869097041958983702264048370902871114013579941370766400374327741701139895604871545254810788060989321379840000000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 3669061525201986116986042564043201249662887058951344624741587056124025872191594052231344641973375143704409198931927446626 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 141 + 1 = 1898143759076170969428526414110767793728175011895349373797246196996101911759765533248506853474785138972002542682916216702019230820297304827075914771733278062452780211579860725280286887880928321116599494314557440000000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 43567691688637475591797527491957656843625867559506379997327724626650657179733050998683257189962751872145927880822561812861 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 142 + 1 = 269536413788816277658850750803729026709400851689139611079208959973446471469886705721287973193419489734024361060974102771686730776482217285444779897586125484868294790044340222989800738079091821598557128192667156480000000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 519168964585534790669805677866941861724525489636345037042525780604373672243586793289412792839959190577891507749791445310427 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 143 + 1 = 38543707171800727705215657364933250819444321791546964384326881276202845420193798918144180166658987031965483631719296696351202501036957071818603525354815944336166154976340651887541505545310130488593669331551403376640000000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 6208357848239800658568461517030403541540348669723511459510131092377601583132560440574341633889190923631632023573844103401298 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 144 + 1 = 5550293832739304789551054660550388117999982337982762871343070903773209740507907044212761943998894132603029642967578724274573160149321818341878907651093495984407926316593053871805976798524658790357488383743402086236160000000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 74500294178877607902821538204364842498484184036682137514121573108531218997590725286892099606670291083579584282886129240815565 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 145 + 1 = 804792605747199194484902925779806277109997439007500616344745281047115412373646521410850481879839649227439298230298915019813108221651663659572441609408556917739149315905992811411866635786075524601835815642793302504243200000000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 897102338502803811794374820046926007295111348643549607832559709145227808897672222303246240972613115479519100334524335032445014 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 146 + 1 = 117499720439091082394795827163851716458059626095095089986332811032878850206552392125984170354456588787206137541623641592892713800361142894297576474973649309989915800122274950466132528824767026591868029083847822165619507200000000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 10839728799148578440176054427271218996191720524198523792538121616345218523611891649234883764651374415242858382120983091362930337 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 147 + 1 = 17272458904546389112034986593086202319334765035978978227990923221833190980363201642519673042105118551719302218618675314155228928653088005461743741821126448568517622617974417718521481737240752909004600275325629858346067558400000000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 131424727142750382474286269190923203841500326384006987785611252350912451307453702011697956519506894801186429400911741017331695306 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 148 + 1 = 2556323917872865588581178015776757943261545225324888777742656636831312265093753843092911610231557545654456728355563946494973881440657024808338073789526714388140608147460213822341179297111631430532680840748193219035217998643200000000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 1598850811637178857826273172811982862963507742863057186417525409150432264729960649383609813475485299408187547556008689215101638520 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 149 + 1 = 380892263763056972698595524350736933545970238573408427883655838887865527498969322620843829924502074302514052524979028027751108334657896696442372994639480443832950613971571859528835715269633083149369445271480789636247481797836800000000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 19516461353510194489901061367198238556022303763746537281997571445472836477676841916847932010513776105098409331863863764475049181136 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
  · exfalso
    rw [show Nat.factorial 150 + 1 = 57133839564458545904789328652610540031895535786011264182548375833179829124845398393126574488675311145377107878746854204162666250198684504466355949195922066574942592095735778929325357290444962472405416790722118445437122269675520000000000000000000000000000000000001 by decide +kernel] at h
    rcases Nat.lt_or_ge m 239026859504237610909102395888679607568840426470595308508788933821499178187866901887662192081798769842566729270704183990506171508911 with hm | hm
    · have := Nat.pow_le_pow_left (Nat.le_of_lt_succ hm) 2
      norm_num at this; linarith
    · have := Nat.pow_le_pow_left hm 2
      norm_num at this; linarith
