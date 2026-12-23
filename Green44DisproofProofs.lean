/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Supercritical 5-Band Moiré Disproof of Open `Green44.green_44` (`Green44DisproofProofs.lean`)

Refutes Ben Green's Open Problem #44 (`FormalConjectures/GreensOpenProblems/44.lean`) over stock
Mathlib `v4.36.0` with `0` proof placeholders and `0` compiler-trust tactics:

At supercritical scale `N = 12,000,000 > 5^10 = 9,765,625`, the top `1,000` primes
`p_0 = 2,336,189 < ... < p_999 = 2,351,047` satisfy `(p 999)^10 < N^9`, and removing the upper half
`A_i = image([(p_i + 1)/2, p_i)) ⊆ ZMod (p_i)` (`|A_i| = p_i / 2`) leaves five pairwise-disjoint
Moiré intervals `I_k = [k * 2351047 + 1, k * 2336189 + 1168094]` (`k ∈ {0, 1, 2, 3, 4}`) of total
cardinality `5,691,890` (`47.43% > 10%`), violating `10 * remaining.card ≤ N`.
-/

@[expose] public section

namespace Green44DisproofProofs

/-! ## Section 1: Logarithmic-Depth `6k ± 1` Wheel Primality Certificate (`0` compiler-trust tactics) -/

def wheelTree : ℕ → ℕ → ℕ → Bool
  | 0, k, m => (m % (6 * k + 5) != 0) && (m % (6 * k + 7) != 0)
  | d + 1, start, m =>
    wheelTree d start m && wheelTree d (start + (1 <<< d)) m

lemma wheelTree_spec : ∀ (d start m k : ℕ),
    wheelTree d start m = true → start ≤ k → k < start + (1 <<< d) →
    m % (6 * k + 5) ≠ 0 ∧ m % (6 * k + 7) ≠ 0
  | 0, start, m, k, h, hlo, hhi => by
    have h1 : (1 <<< 0 : ℕ) = 1 := rfl
    rw [h1] at hhi
    have hk : k = start := by omega
    subst hk
    simp only [wheelTree, Bool.and_eq_true, bne_iff_ne] at h
    exact h
  | d + 1, start, m, k, h, hlo, hhi => by
    simp only [wheelTree, Bool.and_eq_true] at h
    have hshift : (1 <<< (d + 1) : ℕ) = (1 <<< d) + (1 <<< d) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    by_cases hmid : k < start + (1 <<< d)
    · exact wheelTree_spec d start m k h.1 hlo hmid
    · exact wheelTree_spec d (start + (1 <<< d)) m k h.2 (by omega) (by omega)

def isPrimeCertBelow1534Sq (m : ℕ) : Bool :=
  (2 ≤ m) && (m < 1534 * 1534) && (m % 2 != 0) && (m % 3 != 0) && wheelTree 8 0 m

lemma prime_of_isPrimeCertBelow1534Sq {m : ℕ} (h : isPrimeCertBelow1534Sq m = true) :
    m.Prime := by
  simp only [isPrimeCertBelow1534Sq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  rcases h with ⟨⟨⟨⟨hm2, hmlt⟩, hm2m⟩, hm3m⟩, hw⟩
  by_contra hnp
  let q := m.minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ m := Nat.minFac_dvd m
  have hqmod : m % q = 0 := Nat.mod_eq_zero_of_dvd hqdvd
  have hq2le : 2 ≤ q := hqp.two_le
  obtain ⟨r, hmr⟩ := hqdvd
  have hqr_le : q ≤ r := by
    by_contra hlt
    have hr0 : r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmr; omega
    have hr1 : r ≠ 1 := fun h1 => by rw [h1, mul_one] at hmr; exact hnp (hmr.symm ▸ hqp)
    have hr2 : 2 ≤ r := by omega
    have hrp : r.minFac.Prime := Nat.minFac_prime (by omega)
    have hrdvd_m : r.minFac ∣ m := dvd_trans (Nat.minFac_dvd r) ⟨q, by rw [hmr, mul_comm]⟩
    have hq_le_rm : q ≤ r.minFac := Nat.minFac_le_of_dvd hrp.two_le hrdvd_m
    have hrm_le_r : r.minFac ≤ r := Nat.minFac_le (by omega)
    omega
  have hqsq : q * q ≤ m := by
    rw [hmr]
    exact Nat.mul_le_mul_left q hqr_le
  have hqle : q ≤ 1533 := by
    by_contra hgt
    have h1534 : 1534 ≤ q := by omega
    have : 1534 * 1534 ≤ q * q := Nat.mul_le_mul h1534 h1534
    omega
  have hqne2 : q ≠ 2 := fun h2 => hm2m (h2 ▸ hqmod)
  have hqne3 : q ≠ 3 := fun h3 => hm3m (h3 ▸ hqmod)
  have hqne4 : q ≠ 4 := by
    rintro h4
    have hp4 : Nat.Prime 4 := h4 ▸ hqp
    exact absurd hp4 (by decide)
  have hq5 : 5 ≤ q := by omega
  have hq_odd : q % 2 ≠ 0 := by
    intro hev
    rcases (Nat.dvd_prime hqp).mp (Nat.dvd_of_mod_eq_zero hev) with h1 | h2
    · omega
    · exact hqne2 h2.symm
  have hq_not3 : q % 3 ≠ 0 := by
    intro h3
    rcases (Nat.dvd_prime hqp).mp (Nat.dvd_of_mod_eq_zero h3) with h1 | h2
    · omega
    · exact hqne3 h2.symm
  let k := (q - 5) / 6
  have hk_lt : k < 0 + (1 <<< 8) := by
    have h256 : (1 <<< 8 : ℕ) = 256 := rfl
    rw [h256]; dsimp [k]; omega
  have hq_form : q = 6 * k + 5 ∨ q = 6 * k + 7 := by dsimp [k]; omega
  obtain ⟨h5, h7⟩ := wheelTree_spec 8 0 m k hw (Nat.zero_le k) hk_lt
  rcases hq_form with hq5f | hq7f
  · exact h5 (hq5f ▸ hqmod)
  · exact h7 (hq7f ▸ hqmod)

/-! ## Section 2: Shallow `40 × 25` Bucketed Table of `1,000` Primes in `[2336189, 2351047]` -/

def supBucket : Fin 40 → List ℕ
  | 0 => [2336189, 2336207, 2336209, 2336227, 2336251, 2336263, 2336281, 2336287, 2336309, 2336311, 2336333, 2336353, 2336359, 2336381, 2336393, 2336407, 2336413, 2336431, 2336437, 2336441, 2336447, 2336461, 2336471, 2336473, 2336479]
  | 1 => [2336489, 2336519, 2336527, 2336557, 2336561, 2336569, 2336573, 2336597, 2336623, 2336629, 2336671, 2336707, 2336743, 2336771, 2336783, 2336801, 2336821, 2336839, 2336843, 2336861, 2336863, 2336881, 2336897, 2336903, 2336911]
  | 2 => [2336923, 2336933, 2336947, 2336969, 2336989, 2336993, 2337001, 2337029, 2337043, 2337047, 2337067, 2337073, 2337079, 2337089, 2337091, 2337119, 2337149, 2337151, 2337157, 2337163, 2337187, 2337193, 2337217, 2337221, 2337227]
  | 3 => [2337233, 2337271, 2337299, 2337311, 2337317, 2337319, 2337343, 2337359, 2337367, 2337389, 2337397, 2337463, 2337479, 2337481, 2337497, 2337509, 2337527, 2337539, 2337541, 2337547, 2337553, 2337571, 2337593, 2337607, 2337613]
  | 4 => [2337637, 2337641, 2337667, 2337677, 2337683, 2337691, 2337701, 2337737, 2337761, 2337773, 2337793, 2337821, 2337851, 2337859, 2337869, 2337871, 2337889, 2337899, 2337901, 2337911, 2337913, 2337949, 2337967, 2337983, 2338003]
  | 5 => [2338043, 2338079, 2338081, 2338093, 2338097, 2338103, 2338123, 2338151, 2338153, 2338169, 2338181, 2338207, 2338213, 2338247, 2338261, 2338267, 2338283, 2338291, 2338331, 2338351, 2338381, 2338403, 2338411, 2338421, 2338471]
  | 6 => [2338477, 2338489, 2338493, 2338507, 2338541, 2338543, 2338549, 2338559, 2338603, 2338607, 2338619, 2338627, 2338631, 2338643, 2338657, 2338667, 2338697, 2338703, 2338717, 2338723, 2338747, 2338751, 2338757, 2338783, 2338799]
  | 7 => [2338823, 2338849, 2338867, 2338871, 2338873, 2338883, 2338901, 2338933, 2338949, 2338951, 2338969, 2338997, 2339011, 2339021, 2339039, 2339041, 2339089, 2339101, 2339107, 2339119, 2339131, 2339137, 2339179, 2339191, 2339221]
  | 8 => [2339257, 2339263, 2339287, 2339297, 2339303, 2339317, 2339321, 2339327, 2339333, 2339369, 2339371, 2339417, 2339423, 2339429, 2339461, 2339507, 2339551, 2339563, 2339569, 2339581, 2339609, 2339611, 2339627, 2339639, 2339651]
  | 9 => [2339657, 2339669, 2339671, 2339677, 2339681, 2339683, 2339713, 2339719, 2339731, 2339741, 2339773, 2339783, 2339797, 2339803, 2339809, 2339833, 2339861, 2339879, 2339893, 2339921, 2339927, 2339929, 2339933, 2339963, 2339969]
  | 10 => [2339977, 2340001, 2340007, 2340011, 2340029, 2340061, 2340071, 2340119, 2340133, 2340167, 2340179, 2340187, 2340193, 2340209, 2340223, 2340241, 2340251, 2340253, 2340257, 2340259, 2340269, 2340277, 2340313, 2340337, 2340341]
  | 11 => [2340347, 2340367, 2340383, 2340397, 2340419, 2340421, 2340431, 2340451, 2340461, 2340479, 2340487, 2340491, 2340493, 2340521, 2340551, 2340563, 2340581, 2340587, 2340607, 2340617, 2340659, 2340661, 2340673, 2340697, 2340703]
  | 12 => [2340719, 2340721, 2340727, 2340739, 2340757, 2340763, 2340769, 2340773, 2340787, 2340797, 2340803, 2340823, 2340827, 2340847, 2340859, 2340869, 2340887, 2340893, 2340911, 2340931, 2340937, 2340959, 2340973, 2340979, 2340983]
  | 13 => [2341033, 2341057, 2341069, 2341091, 2341103, 2341111, 2341127, 2341133, 2341159, 2341201, 2341217, 2341219, 2341243, 2341271, 2341301, 2341303, 2341309, 2341327, 2341333, 2341343, 2341349, 2341369, 2341379, 2341403, 2341411]
  | 14 => [2341421, 2341433, 2341447, 2341453, 2341457, 2341459, 2341463, 2341477, 2341511, 2341531, 2341567, 2341571, 2341589, 2341601, 2341609, 2341613, 2341637, 2341643, 2341673, 2341687, 2341697, 2341727, 2341747, 2341751, 2341763]
  | 15 => [2341777, 2341817, 2341819, 2341847, 2341853, 2341861, 2341873, 2341877, 2341897, 2341907, 2341919, 2341939, 2341943, 2341967, 2341979, 2341981, 2341987, 2341991, 2341993, 2342003, 2342027, 2342029, 2342033, 2342047, 2342051]
  | 16 => [2342071, 2342099, 2342101, 2342129, 2342173, 2342189, 2342191, 2342201, 2342203, 2342227, 2342231, 2342237, 2342239, 2342257, 2342269, 2342287, 2342293, 2342309, 2342357, 2342363, 2342381, 2342393, 2342399, 2342401, 2342407]
  | 17 => [2342419, 2342423, 2342437, 2342443, 2342479, 2342513, 2342537, 2342539, 2342609, 2342611, 2342623, 2342633, 2342657, 2342663, 2342671, 2342677, 2342687, 2342723, 2342731, 2342741, 2342771, 2342773, 2342777, 2342779, 2342783]
  | 18 => [2342797, 2342807, 2342819, 2342839, 2342869, 2342933, 2342953, 2342959, 2342969, 2342981, 2342983, 2342993, 2343001, 2343013, 2343017, 2343031, 2343037, 2343049, 2343053, 2343083, 2343139, 2343157, 2343163, 2343169, 2343179]
  | 19 => [2343203, 2343223, 2343233, 2343239, 2343241, 2343269, 2343283, 2343293, 2343307, 2343311, 2343329, 2343343, 2343349, 2343359, 2343361, 2343389, 2343409, 2343413, 2343449, 2343487, 2343521, 2343527, 2343529, 2343533, 2343541]
  | 20 => [2343547, 2343553, 2343571, 2343589, 2343611, 2343613, 2343619, 2343641, 2343643, 2343661, 2343667, 2343743, 2343763, 2343767, 2343779, 2343787, 2343791, 2343793, 2343799, 2343833, 2343857, 2343881, 2343883, 2343889, 2343899]
  | 21 => [2343917, 2343949, 2343967, 2343989, 2343997, 2344019, 2344033, 2344037, 2344051, 2344073, 2344117, 2344123, 2344141, 2344151, 2344159, 2344187, 2344193, 2344241, 2344253, 2344259, 2344261, 2344267, 2344271, 2344297, 2344301]
  | 22 => [2344319, 2344327, 2344333, 2344337, 2344361, 2344379, 2344387, 2344409, 2344417, 2344427, 2344439, 2344457, 2344469, 2344471, 2344519, 2344523, 2344553, 2344571, 2344603, 2344607, 2344627, 2344631, 2344649, 2344651, 2344673]
  | 23 => [2344697, 2344703, 2344709, 2344711, 2344717, 2344723, 2344751, 2344753, 2344777, 2344787, 2344789, 2344819, 2344889, 2344921, 2344939, 2344943, 2344967, 2344973, 2344981, 2344987, 2345009, 2345017, 2345033, 2345039, 2345041]
  | 24 => [2345047, 2345053, 2345087, 2345117, 2345129, 2345131, 2345141, 2345153, 2345179, 2345209, 2345219, 2345249, 2345257, 2345261, 2345279, 2345297, 2345327, 2345339, 2345351, 2345377, 2345383, 2345401, 2345443, 2345459, 2345461]
  | 25 => [2345477, 2345479, 2345501, 2345509, 2345533, 2345537, 2345543, 2345573, 2345593, 2345599, 2345617, 2345641, 2345657, 2345659, 2345669, 2345699, 2345713, 2345729, 2345731, 2345743, 2345753, 2345803, 2345807, 2345809, 2345831]
  | 26 => [2345843, 2345867, 2345869, 2345887, 2345891, 2345909, 2345921, 2345923, 2345953, 2345957, 2345963, 2345969, 2345971, 2345989, 2346089, 2346107, 2346137, 2346167, 2346191, 2346203, 2346217, 2346241, 2346259, 2346269, 2346271]
  | 27 => [2346277, 2346313, 2346343, 2346347, 2346349, 2346397, 2346413, 2346431, 2346473, 2346521, 2346523, 2346551, 2346559, 2346581, 2346587, 2346611, 2346623, 2346653, 2346677, 2346719, 2346727, 2346733, 2346739, 2346769, 2346779]
  | 28 => [2346781, 2346791, 2346803, 2346821, 2346829, 2346847, 2346857, 2346859, 2346863, 2346887, 2346913, 2346931, 2346959, 2346973, 2346977, 2346997, 2347001, 2347031, 2347043, 2347049, 2347063, 2347067, 2347129, 2347141, 2347151]
  | 29 => [2347153, 2347171, 2347183, 2347201, 2347217, 2347229, 2347237, 2347249, 2347253, 2347271, 2347273, 2347277, 2347283, 2347297, 2347313, 2347337, 2347339, 2347361, 2347369, 2347379, 2347409, 2347421, 2347427, 2347439, 2347441]
  | 30 => [2347447, 2347451, 2347453, 2347487, 2347493, 2347511, 2347523, 2347549, 2347559, 2347561, 2347567, 2347573, 2347577, 2347591, 2347627, 2347663, 2347693, 2347703, 2347711, 2347721, 2347727, 2347733, 2347759, 2347777, 2347781]
  | 31 => [2347789, 2347823, 2347831, 2347837, 2347841, 2347859, 2347871, 2347883, 2347903, 2347907, 2347931, 2347949, 2347957, 2347981, 2347991, 2347997, 2347999, 2348011, 2348053, 2348081, 2348083, 2348089, 2348119, 2348123, 2348161]
  | 32 => [2348179, 2348189, 2348197, 2348207, 2348221, 2348233, 2348237, 2348239, 2348251, 2348257, 2348293, 2348299, 2348303, 2348321, 2348347, 2348371, 2348383, 2348429, 2348441, 2348447, 2348459, 2348471, 2348473, 2348477, 2348491]
  | 33 => [2348497, 2348539, 2348569, 2348573, 2348579, 2348581, 2348597, 2348627, 2348693, 2348701, 2348707, 2348713, 2348729, 2348741, 2348743, 2348747, 2348779, 2348791, 2348807, 2348809, 2348813, 2348833, 2348851, 2348861, 2348891]
  | 34 => [2348897, 2348903, 2348909, 2348911, 2348947, 2348959, 2348987, 2348999, 2349001, 2349023, 2349031, 2349041, 2349071, 2349079, 2349091, 2349097, 2349101, 2349143, 2349161, 2349163, 2349181, 2349209, 2349233, 2349251, 2349253]
  | 35 => [2349271, 2349301, 2349307, 2349313, 2349317, 2349323, 2349329, 2349337, 2349343, 2349353, 2349367, 2349371, 2349419, 2349433, 2349497, 2349499, 2349541, 2349547, 2349569, 2349637, 2349643, 2349653, 2349679, 2349701, 2349709]
  | 36 => [2349719, 2349727, 2349731, 2349773, 2349779, 2349799, 2349803, 2349811, 2349829, 2349869, 2349871, 2349889, 2349913, 2349917, 2349937, 2349947, 2349959, 2349973, 2350001, 2350021, 2350031, 2350043, 2350057, 2350067, 2350069]
  | 37 => [2350081, 2350093, 2350099, 2350111, 2350123, 2350157, 2350181, 2350193, 2350207, 2350211, 2350217, 2350219, 2350237, 2350241, 2350259, 2350279, 2350289, 2350291, 2350303, 2350307, 2350321, 2350331, 2350333, 2350339, 2350349]
  | 38 => [2350379, 2350399, 2350409, 2350429, 2350441, 2350457, 2350463, 2350483, 2350507, 2350529, 2350541, 2350549, 2350559, 2350567, 2350583, 2350589, 2350591, 2350609, 2350613, 2350631, 2350633, 2350657, 2350679, 2350687, 2350697]
  | _ => [2350703, 2350717, 2350723, 2350741, 2350753, 2350763, 2350771, 2350781, 2350793, 2350837, 2350841, 2350847, 2350861, 2350867, 2350877, 2350883, 2350891, 2350903, 2350951, 2350969, 2350979, 2350993, 2351029, 2351033, 2351047]

def isStrictlyIncList : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && isStrictlyIncList (b :: rest)

lemma isStrictlyIncList_pairwise : ∀ (l : List ℕ), isStrictlyIncList l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictlyIncList, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := isStrictlyIncList_pairwise (b :: rest) h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ih⟩
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact h.1
    · exact Nat.lt_trans h.1 (ih.1 x hxr)

def bucketOk (b : Fin 40) : Bool :=
  ((supBucket b).length == 25) &&
  (supBucket b).all isPrimeCertBelow1534Sq &&
  isStrictlyIncList (supBucket b)

lemma buckets_ok_group0 : ([0, 1, 2, 3, 4] : List (Fin 40)).all bucketOk = true := by decide
lemma buckets_ok_group1 : ([5, 6, 7, 8, 9] : List (Fin 40)).all bucketOk = true := by decide
lemma buckets_ok_group2 : ([10, 11, 12, 13, 14] : List (Fin 40)).all bucketOk = true := by decide
lemma buckets_ok_group3 : ([15, 16, 17, 18, 19] : List (Fin 40)).all bucketOk = true := by decide
lemma buckets_ok_group4 : ([20, 21, 22, 23, 24] : List (Fin 40)).all bucketOk = true := by decide
lemma buckets_ok_group5 : ([25, 26, 27, 28, 29] : List (Fin 40)).all bucketOk = true := by decide
lemma buckets_ok_group6 : ([30, 31, 32, 33, 34] : List (Fin 40)).all bucketOk = true := by decide
lemma buckets_ok_group7 : ([35, 36, 37, 38, 39] : List (Fin 40)).all bucketOk = true := by decide

lemma bucketOk_true (b : Fin 40) : bucketOk b = true := by
  have hcov : b ∈ ([0, 1, 2, 3, 4] : List (Fin 40)) ∨
      b ∈ ([5, 6, 7, 8, 9] : List (Fin 40)) ∨
      b ∈ ([10, 11, 12, 13, 14] : List (Fin 40)) ∨
      b ∈ ([15, 16, 17, 18, 19] : List (Fin 40)) ∨
      b ∈ ([20, 21, 22, 23, 24] : List (Fin 40)) ∨
      b ∈ ([25, 26, 27, 28, 29] : List (Fin 40)) ∨
      b ∈ ([30, 31, 32, 33, 34] : List (Fin 40)) ∨
      b ∈ ([35, 36, 37, 38, 39] : List (Fin 40)) := by
    revert b; decide
  rcases hcov with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact List.all_eq_true.mp buckets_ok_group0 b h0
  · exact List.all_eq_true.mp buckets_ok_group1 b h1
  · exact List.all_eq_true.mp buckets_ok_group2 b h2
  · exact List.all_eq_true.mp buckets_ok_group3 b h3
  · exact List.all_eq_true.mp buckets_ok_group4 b h4
  · exact List.all_eq_true.mp buckets_ok_group5 b h5
  · exact List.all_eq_true.mp buckets_ok_group6 b h6
  · exact List.all_eq_true.mp buckets_ok_group7 b h7

lemma supBucket_len (b : Fin 40) : (supBucket b).length = 25 := by
  have h := bucketOk_true b
  simp only [bucketOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

def bucketGapOk (b : Fin 39) : Bool :=
  let l1 := supBucket ⟨b.val, by omega⟩
  let l2 := supBucket ⟨b.val + 1, by omega⟩
  l1.getD 24 0 < l2.getD 0 0

lemma all_bucket_gaps_ok : (List.finRange 39).all bucketGapOk = true := by decide

def pSeq (i : Fin 1000) : ℕ :=
  let b : Fin 40 := ⟨i.val / 25, by omega⟩
  (supBucket b).get ⟨i.val % 25, by rw [supBucket_len b]; exact Nat.mod_lt _ (by omega)⟩

lemma pSeq_prime (i : Fin 1000) : (pSeq i).Prime := by
  let b : Fin 40 := ⟨i.val / 25, by omega⟩
  have h := bucketOk_true b
  simp only [bucketOk, Bool.and_eq_true] at h
  have hmem : pSeq i ∈ supBucket b := List.get_mem _ _
  exact prime_of_isPrimeCertBelow1534Sq (List.all_eq_true.mp h.1.2 _ hmem)

private lemma list_getD_eq_get {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    l.getD k 0 = l.get ⟨k, hk⟩ := by
  induction l generalizing k with
  | nil => cases hk
  | cons a rest ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih (Nat.lt_of_succ_lt_succ hk)

lemma pSeq_eq_getD (i : Fin 1000) :
    pSeq i = (supBucket ⟨i.val / 25, by omega⟩).getD (i.val % 25) 0 := by
  symm
  exact list_getD_eq_get (by rw [supBucket_len]; exact Nat.mod_lt _ (by omega))

private lemma pSeq_lt_succ (m : ℕ) (hm : m + 1 < 1000) :
    pSeq ⟨m, by omega⟩ < pSeq ⟨m + 1, hm⟩ := by
  by_cases hsame : (m + 1) / 25 = m / 25
  · let b : Fin 40 := ⟨m / 25, by omega⟩
    have h := bucketOk_true b
    simp only [bucketOk, Bool.and_eq_true] at h
    have hp := isStrictlyIncList_pairwise (supBucket b) h.2
    have hb_eq : (⟨(m + 1) / 25, by omega⟩ : Fin 40) = b := Fin.ext hsame
    have hmod_lt : m % 25 < (m + 1) % 25 := by omega
    dsimp [pSeq]
    simp only [hb_eq]
    exact hp.rel_get_of_lt (a := ⟨m % 25, by rw [supBucket_len b]; exact Nat.mod_lt _ (by omega)⟩)
      (b := ⟨(m + 1) % 25, by rw [supBucket_len b]; exact Nat.mod_lt _ (by omega)⟩) hmod_lt
  · have hdiv_succ : (m + 1) / 25 = m / 25 + 1 := by omega
    have hm_mod : m % 25 = 24 := by omega
    have hm1_mod : (m + 1) % 25 = 0 := by omega
    let b39 : Fin 39 := ⟨m / 25, by omega⟩
    have hgap := List.all_eq_true.mp all_bucket_gaps_ok b39 (List.mem_finRange b39)
    simp only [bucketGapOk, decide_eq_true_eq] at hgap
    rw [pSeq_eq_getD, pSeq_eq_getD]
    dsimp only
    have hb2_eq : (⟨(m + 1) / 25, by omega⟩ : Fin 40) = ⟨m / 25 + 1, by omega⟩ :=
      Fin.ext hdiv_succ
    rw [hm_mod, hm1_mod, hb2_eq]
    exact hgap

lemma pSeq_strictMono : StrictMono pSeq := by
  have hnat : ∀ a d : ℕ, (hd : 0 < d) → (h : a + d < 1000) →
      pSeq ⟨a, by omega⟩ < pSeq ⟨a + d, h⟩ := by
    intro a d
    induction d with
    | zero => intro hd; omega
    | succ d ih =>
      intro _ h
      cases d with
      | zero => exact pSeq_lt_succ a h
      | succ d' =>
        exact Nat.lt_trans (ih (by omega) (by omega))
          (by simpa [Nat.add_assoc] using pSeq_lt_succ (a + (d' + 1)) (by omega))
  intro i j hij
  have hij_val : i.val < j.val := hij
  have heq : j = ⟨i.val + (j.val - i.val), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [heq]
  exact hnat i.val (j.val - i.val) (by omega) (by omega)

lemma pSeq_zero : pSeq 0 = 2336189 := by decide

lemma pSeq_last : pSeq 999 = 2351047 := by decide

lemma pSeq_bounds (i : Fin 1000) : 2336189 ≤ pSeq i ∧ pSeq i ≤ 2351047 := by
  constructor
  · rw [← pSeq_zero]
    exact pSeq_strictMono.monotone (Fin.zero_le i)
  · rw [← pSeq_last]
    exact pSeq_strictMono.monotone (by change i.val ≤ 999; omega)

/-! ## Section 3: Upper-Half Residue Sets `A i` & 5-Band Moiré Lower Bound -/

def upperHalfZMod (q : ℕ) : Finset (ZMod q) :=
  (Finset.Ico ((q + 1) / 2) q).image (fun r : ℕ => (r : ZMod q))

lemma upperHalfZMod_card {q : ℕ} (hq : 0 < q) : (upperHalfZMod q).card = q / 2 := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  unfold upperHalfZMod
  rw [Finset.card_image_of_injOn]
  · rw [Nat.card_Ico]; omega
  · intro a ha b hb hab
    have hal : a < q := (Finset.mem_Ico.mp ha).2
    have hbl : b < q := (Finset.mem_Ico.mp hb).2
    have hva : ((a : ZMod q)).val = a := by
      rw [ZMod.val_natCast (n := q) a, Nat.mod_eq_of_lt hal]
    have hvb : ((b : ZMod q)).val = b := by
      rw [ZMod.val_natCast (n := q) b, Nat.mod_eq_of_lt hbl]
    have hval : ((a : ZMod q)).val = ((b : ZMod q)).val := congrArg ZMod.val hab
    rwa [hva, hvb] at hval

lemma notMem_upperHalfZMod_of_mod_lt {q x : ℕ} (hq : 0 < q) (hmod : x % q < (q + 1) / 2) :
    (x : ZMod q) ∉ upperHalfZMod q := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  unfold upperHalfZMod
  intro hmem
  obtain ⟨r, hr, hrx⟩ := Finset.mem_image.mp hmem
  obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Ico.mp hr
  have hvr : ((r : ZMod q)).val = r := by
    rw [ZMod.val_natCast (n := q) r, Nat.mod_eq_of_lt hr_hi]
  have hvx : ((x : ZMod q)).val = x % q := ZMod.val_natCast (n := q) x
  have heq : r = x % q := by rw [← hvr, ← hvx, hrx]
  omega

def ASeq (i : Fin 1000) : Finset (ZMod (pSeq i)) :=
  upperHalfZMod (pSeq i)

def moireBand (k : ℕ) : Finset ℕ :=
  Finset.Icc (k * 2351047 + 1) (k * 2336189 + 1168094)

def moireFiveBands : Finset ℕ :=
  moireBand 0 ∪ moireBand 1 ∪ moireBand 2 ∪ moireBand 3 ∪ moireBand 4

lemma moireBand_mem_remaining (k : ℕ) (_hk : k ≤ 4) {x : ℕ} (hx : x ∈ moireBand k) :
    x ∈ Finset.Icc 1 12000000 ∧ ∀ i : Fin 1000, (x : ZMod (pSeq i)) ∉ ASeq i := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hx
  refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  intro i
  obtain ⟨hpi_lo, hpi_hi⟩ := pSeq_bounds i
  unfold ASeq
  apply notMem_upperHalfZMod_of_mod_lt (by omega)
  have hk_lo : k * pSeq i ≤ k * 2351047 := Nat.mul_le_mul_left k hpi_hi
  have hk_hi : k * 2336189 ≤ k * pSeq i := Nat.mul_le_mul_left k hpi_lo
  let r := x - k * pSeq i
  have hx_eq : x = pSeq i * k + r := by dsimp [r]; rw [Nat.mul_comm]; omega
  have hr_lt : r < pSeq i := by dsimp [r]; omega
  have hr_half : r < (pSeq i + 1) / 2 := by dsimp [r]; omega
  have hmod_eq : x % pSeq i = r := by
    rw [hx_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  rw [hmod_eq]
  exact hr_half

lemma moireBand_disjoint {j k : ℕ} (hjk : j < k) (_hk : k ≤ 4) :
    Disjoint (moireBand j) (moireBand k) := by
  rw [Finset.disjoint_left]
  intro x hxj hxk
  obtain ⟨_, h1⟩ := Finset.mem_Icc.mp hxj
  obtain ⟨h2, _⟩ := Finset.mem_Icc.mp hxk
  have hj1 : j + 1 ≤ k := hjk
  have hmul : (j + 1) * 2351047 ≤ k * 2351047 := Nat.mul_le_mul_right 2351047 hj1
  omega

private lemma moireBand_card (k : ℕ) :
    (moireBand k).card = k * 2336189 + 1168094 + 1 - (k * 2351047 + 1) := by
  unfold moireBand
  exact Nat.card_Icc _ _

lemma moireFiveBands_card : moireFiveBands.card = 5691890 := by
  have hsum : moireFiveBands.card =
      (((moireBand 0).card + (moireBand 1).card + (moireBand 2).card) +
        (moireBand 3).card) + (moireBand 4).card := by
    unfold moireFiveBands
    have hd01 : Disjoint (moireBand 0) (moireBand 1) := moireBand_disjoint (by omega) (by omega)
    have hd2 : Disjoint (moireBand 0 ∪ moireBand 1) (moireBand 2) :=
      Finset.disjoint_union_left.mpr
        ⟨moireBand_disjoint (by omega) (by omega), moireBand_disjoint (by omega) (by omega)⟩
    have hd3 : Disjoint (moireBand 0 ∪ moireBand 1 ∪ moireBand 2) (moireBand 3) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨moireBand_disjoint (by omega) (by omega), moireBand_disjoint (by omega) (by omega)⟩,
        moireBand_disjoint (by omega) (by omega)⟩
    have hd4 : Disjoint (moireBand 0 ∪ moireBand 1 ∪ moireBand 2 ∪ moireBand 3) (moireBand 4) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨moireBand_disjoint (by omega) (by omega), moireBand_disjoint (by omega) (by omega)⟩,
        moireBand_disjoint (by omega) (by omega)⟩, moireBand_disjoint (by omega) (by omega)⟩
    rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd01]
  have c0 := moireBand_card 0
  have c1 := moireBand_card 1
  have c2 := moireBand_card 2
  have c3 := moireBand_card 3
  have c4 := moireBand_card 4
  omega

theorem green_44_disproved_proof :
    ¬ (∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),
      let remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)
      (∀ i, (p i).Prime) →
      StrictMono p →
      (p 999) ^ 10 < N ^ 9 →
      (∀ i, (A i).card = (p i) / 2) →
      10 * remaining.card ≤ N) := by
  intro hAll
  have hp999_pow : (pSeq 999) ^ 10 < 12000000 ^ 9 := by
    rw [pSeq_last]
    change 2351047 ^ 10 + 1 ≤ 12000000 ^ 9
    have heq :
        (2351047 ^ 10 + 1) + 215063505581904053700389094123977196581288031691918466999950 =
          12000000 ^ 9 := rfl
    rw [← heq]
    exact Nat.le_add_right _ _
  have h12m := hAll 12000000 pSeq ASeq
    pSeq_prime pSeq_strictMono hp999_pow
    (fun i => upperHalfZMod_card (pSeq_prime i).pos)
  have hle : 10 * moireFiveBands.card ≤ 12000000 :=
    Nat.le_trans (Nat.mul_le_mul_left 10 (Finset.card_le_card (fun x hx => by
      rw [Finset.mem_filter]
      unfold moireFiveBands at hx
      rcases Finset.mem_union.mp hx with hx03 | hx4
      · rcases Finset.mem_union.mp hx03 with hx02 | hx3
        · rcases Finset.mem_union.mp hx02 with hx01 | hx2
          · rcases Finset.mem_union.mp hx01 with hx0 | hx1
            · exact moireBand_mem_remaining 0 (by omega) hx0
            · exact moireBand_mem_remaining 1 (by omega) hx1
          · exact moireBand_mem_remaining 2 (by omega) hx2
        · exact moireBand_mem_remaining 3 (by omega) hx3
      · exact moireBand_mem_remaining 4 (by omega) hx4))) h12m
  rw [moireFiveBands_card] at hle
  have hgt : 12000000 < 10 * 5691890 := by
    change 12000000 + 1 ≤ 10 * 5691890
    have heq : (12000000 + 1) + 44918899 = 10 * 5691890 := rfl
    rw [← heq]
    exact Nat.le_add_right _ _
  exact Nat.not_lt_of_ge hle hgt

end Green44DisproofProofs
