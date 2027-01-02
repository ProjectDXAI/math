/-
Paper LXII Standalone Leaf 3: Exact 3^(d - 1) vs. 3^k = d^(log_2 3) Tangent
Conditioning Dichotomy on the Linearized Symmetric Space (2a - b), with
Alternating-Sign and Prouhet-Thue-Morse Sharpness Witnesses.

Zero explicit imports (Lean 4.37.1 Init prelude only), zero sorry, zero axiom,
literal [] axiom footprint across all 5 checkers.
-/

namespace PaperLXII
namespace SymmetricSpaceTangentConditioning

private theorem nTwoMul (n : Nat) : 2 * n = n + n := by
  rw [Nat.mul_comm 2 n, Nat.mul_add n 1 1, Nat.mul_one]

private theorem nMulAssoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
      change (a * b) * c + a * b = a * (b * c + b)
      rw [nMulAssoc a b c, Nat.mul_add]

def lenM {M : Type} : List M -> Nat
  | [] => 0
  | _ :: xs => lenM xs + 1

def appM {M : Type} : List M -> List M -> List M
  | [], ys => ys
  | x :: xs, ys => x :: appM xs ys

def takeM {M : Type} : Nat -> List M -> List M
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: takeM n xs

def dropM {M : Type} : Nat -> List M -> List M
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => dropM n xs

def zipOp {M : Type} (op : M -> M -> M) : List M -> List M -> List M
  | [], _ => []
  | _ :: _, [] => []
  | a :: as, b :: bs => op a b :: zipOp op as bs

private theorem lenM_app {M : Type} : ∀ (xs ys : List M), lenM (appM xs ys) = lenM xs + lenM ys
  | [], ys => (Nat.zero_add (lenM ys)).symm
  | _ :: xs, ys => by
      change lenM (appM xs ys) + 1 = (lenM xs + 1) + lenM ys
      rw [lenM_app xs ys, Nat.add_assoc (lenM xs) 1 (lenM ys),
          Nat.add_comm 1 (lenM ys), ← Nat.add_assoc]

private theorem takeM_app_exact {M : Type} : ∀ (n : Nat) (xs ys : List M),
    lenM xs = n -> takeM n (appM xs ys) = xs
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, h => False.elim (Nat.noConfusion h)
  | _ + 1, [], _, h => False.elim (Nat.noConfusion h)
  | n + 1, x :: xs, ys, h => congrArg (x :: ·) (takeM_app_exact n xs ys (Nat.succ.inj h))

private theorem dropM_app_exact {M : Type} : ∀ (n : Nat) (xs ys : List M),
    lenM xs = n -> dropM n (appM xs ys) = ys
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, h => False.elim (Nat.noConfusion h)
  | _ + 1, [], _, h => False.elim (Nat.noConfusion h)
  | n + 1, _ :: xs, ys, h => dropM_app_exact n xs ys (Nat.succ.inj h)

def butterflyFwd {M : Type} (op : M -> M -> M) : Nat -> List M -> List M
  | 0, v => v
  | k + 1, v =>
      let L := takeM (2 ^ k) v
      let R := dropM (2 ^ k) v
      appM (butterflyFwd op k L) (butterflyFwd op k (zipOp op L R))

def signedSubMag (a b : Nat) (sa : Bool) : Bool × Nat :=
  cond (Nat.ble b a) (sa, a - b) (Bool.not sa, b - a)

def signedLinSym (x y : Bool × Nat) : Bool × Nat :=
  cond (Bool.beq x.1 y.1) (signedSubMag (2 * x.2) y.2 x.1) (x.1, 2 * x.2 + y.2)

private theorem signedLinSym_mag_le (x y : Bool × Nat) :
    (signedLinSym x y).2 <= 2 * x.2 + y.2 := by
  unfold signedLinSym
  cases Bool.beq x.1 y.1 with
  | false => exact Nat.le_refl _
  | true =>
      unfold signedSubMag
      cases Nat.ble y.2 (2 * x.2) with
      | true => exact Nat.le_trans (Nat.sub_le (2 * x.2) y.2) (Nat.le_add_right _ _)
      | false =>
          change y.2 - 2 * x.2 <= 2 * x.2 + y.2
          rw [Nat.add_comm (2 * x.2) y.2]
          exact Nat.le_trans (Nat.sub_le y.2 (2 * x.2)) (Nat.le_add_right _ _)

def AllMagLe (B : Nat) : List (Bool × Nat) -> Prop
  | [] => True
  | x :: xs => x.2 <= B ∧ AllMagLe B xs

private theorem allMagLe_app (B : Nat) : ∀ (xs ys : List (Bool × Nat)),
    AllMagLe B xs -> AllMagLe B ys -> AllMagLe B (appM xs ys)
  | [], _, _, hy => hy
  | _ :: xs, ys, ⟨hx, hxs⟩, hy => ⟨hx, allMagLe_app B xs ys hxs hy⟩

private theorem allMagLe_mono {B1 B2 : Nat} (hle : B1 <= B2) :
    ∀ (xs : List (Bool × Nat)), AllMagLe B1 xs -> AllMagLe B2 xs
  | [], _ => True.intro
  | _ :: xs, ⟨hx, hxs⟩ => ⟨Nat.le_trans hx hle, allMagLe_mono hle xs hxs⟩

private theorem allMagLe_take (B : Nat) : ∀ (n : Nat) (xs : List (Bool × Nat)),
    AllMagLe B xs -> AllMagLe B (takeM n xs)
  | 0, _, _ => True.intro
  | _ + 1, [], _ => True.intro
  | n + 1, _ :: xs, ⟨hx, hxs⟩ => ⟨hx, allMagLe_take B n xs hxs⟩

private theorem allMagLe_drop (B : Nat) : ∀ (n : Nat) (xs : List (Bool × Nat)),
    AllMagLe B xs -> AllMagLe B (dropM n xs)
  | 0, _, h => h
  | _ + 1, [], _ => True.intro
  | n + 1, _ :: xs, ⟨_, hxs⟩ => allMagLe_drop B n xs hxs

private theorem threeMulSplit (m : Nat) : 3 * m = 2 * m + m := by
  rw [Nat.mul_comm 3 m, Nat.mul_add m 2 1, Nat.mul_one, Nat.mul_comm m 2]

private theorem allMagLe_zip (B : Nat) : ∀ (xs ys : List (Bool × Nat)),
    AllMagLe B xs -> AllMagLe B ys -> AllMagLe (3 * B) (zipOp signedLinSym xs ys)
  | [], _, _, _ => True.intro
  | _ :: _, [], _, _ => True.intro
  | x :: xs, y :: ys, ⟨hx, hxs⟩, ⟨hy, hys⟩ => by
      refine ⟨?_, allMagLe_zip B xs ys hxs hys⟩
      rw [threeMulSplit B]
      exact Nat.le_trans (signedLinSym_mag_le x y) (Nat.add_le_add (Nat.mul_le_mul_left 2 hx) hy)

/-- Theorem 1 (Sharp Polynomial 3^k = d^(log_2 3) Tangent Conditioning Bound for Butterfly). -/
theorem butterfly_linearized_sym_bound :
    ∀ (k B : Nat) (v : List (Bool × Nat)),
      AllMagLe B v -> AllMagLe (3 ^ k * B) (butterflyFwd signedLinSym k v)
  | 0, B, _, hv => by rw [Nat.one_mul]; exact hv
  | k + 1, B, v, hv => by
      have hL := allMagLe_take B (2 ^ k) v hv
      have hR := allMagLe_drop B (2 ^ k) v hv
      have hZ := allMagLe_zip B _ _ hL hR
      have ihL := butterfly_linearized_sym_bound k B _ hL
      have ihR := butterfly_linearized_sym_bound k (3 * B) _ hZ
      rw [← nMulAssoc (3 ^ k) 3 B, ← Nat.pow_succ 3 k] at ihR
      have hle : 3 ^ k * B <= 3 ^ (k + 1) * B := by
        rw [Nat.pow_succ 3 k, nMulAssoc (3 ^ k) 3 B]
        exact Nat.mul_le_mul_left (3 ^ k) (by rw [threeMulSplit B]; exact Nat.le_add_left B (2 * B))
      exact allMagLe_app (3 ^ (k + 1) * B) _ _ (allMagLe_mono hle _ ihL) ihR

def flipSigns : List (Bool × Nat) -> List (Bool × Nat)
  | [] => []
  | x :: xs => (Bool.not x.1, x.2) :: flipSigns xs

def thueMorseSigned : Nat -> Nat -> List (Bool × Nat)
  | 0, mag => [(false, mag)]
  | k + 1, mag => appM (thueMorseSigned k mag) (flipSigns (thueMorseSigned k mag))

def lastMag : List (Bool × Nat) -> Nat
  | [] => 0
  | [x] => x.2
  | _ :: y :: zs => lastMag (y :: zs)

private theorem lastMag_app_nonempty : ∀ (xs ys : List (Bool × Nat)),
    (∃ y ys', ys = y :: ys') -> lastMag (appM xs ys) = lastMag ys
  | [], _, _ => rfl
  | [_], _ :: _, _ => rfl
  | _ :: x2 :: xs, y :: ys', h => lastMag_app_nonempty (x2 :: xs) (y :: ys') h

private theorem pow2_split (k : Nat) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  rw [Nat.pow_succ 2 k, Nat.mul_comm (2 ^ k) 2, nTwoMul]

private theorem thueMorse_len : ∀ (k mag : Nat), lenM (thueMorseSigned k mag) = 2 ^ k
  | 0, _ => rfl
  | k + 1, mag => by
      have hflip : ∀ xs, lenM (flipSigns xs) = lenM xs := by
        intro xs; induction xs with | nil => rfl | cons _ r ih => exact congrArg (· + 1) ih
      change lenM (appM (thueMorseSigned k mag) (flipSigns (thueMorseSigned k mag))) = 2 ^ (k + 1)
      rw [lenM_app, hflip, thueMorse_len k mag, ← pow2_split k]

private theorem zip_self_flip_eq : ∀ (k mag : Nat),
    zipOp signedLinSym (thueMorseSigned k mag) (flipSigns (thueMorseSigned k mag)) =
      thueMorseSigned k (3 * mag)
  | 0, mag => by
      change [(false, 2 * mag + mag)] = [(false, 3 * mag)]
      rw [← threeMulSplit mag]
  | k + 1, mag => by
      let u := thueMorseSigned k mag
      have hflip_app : ∀ xs ys, flipSigns (appM xs ys) = appM (flipSigns xs) (flipSigns ys) := by
        intro xs ys; induction xs with | nil => rfl | cons x r ih => exact congrArg ((Bool.not x.1, x.2) :: ·) ih
      have hflip_flip : ∀ xs, flipSigns (flipSigns xs) = xs := by
        intro xs; induction xs with
        | nil => rfl
        | cons x r ih =>
            have hb : Bool.not (Bool.not x.1) = x.1 := by cases x.1 <;> rfl
            change (Bool.not (Bool.not x.1), x.2) :: flipSigns (flipSigns r) = x :: r; rw [hb, ih]
      have hzip_app : ∀ a1 a2 b1 b2, lenM a1 = lenM b1 ->
          zipOp signedLinSym (appM a1 a2) (appM b1 b2) =
            appM (zipOp signedLinSym a1 b1) (zipOp signedLinSym a2 b2) := by
        intro a1; induction a1 with
        | nil => intro _ b1 _ h; cases b1 with | nil => rfl | cons _ _ => exact False.elim (Nat.noConfusion h)
        | cons x r ih =>
            intro a2 b1 b2 h; cases b1 with
            | nil => exact False.elim (Nat.noConfusion h)
            | cons y rB => exact congrArg (signedLinSym x y :: ·) (ih a2 rB b2 (Nat.succ.inj h))
      have hzip_flip : ∀ xs ys,
          zipOp signedLinSym (flipSigns xs) (flipSigns ys) = flipSigns (zipOp signedLinSym xs ys) := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons x r ih =>
            intro ys; cases ys with
            | nil => rfl
            | cons y rY =>
                have hsym : signedLinSym (Bool.not x.1, x.2) (Bool.not y.1, y.2) =
                            (Bool.not (signedLinSym x y).1, (signedLinSym x y).2) := by
                  unfold signedLinSym signedSubMag
                  cases x.1 <;> cases y.1 <;> cases Nat.ble y.2 (2 * x.2) <;> rfl
                change signedLinSym (Bool.not x.1, x.2) (Bool.not y.1, y.2) ::
                       zipOp signedLinSym (flipSigns r) (flipSigns rY) =
                       (Bool.not (signedLinSym x y).1, (signedLinSym x y).2) ::
                       flipSigns (zipOp signedLinSym r rY)
                rw [hsym, ih rY]
      have hflen : ∀ xs, lenM (flipSigns xs) = lenM xs := by
        intro xs; induction xs with | nil => rfl | cons _ r ih => exact congrArg (· + 1) ih
      have hbot : zipOp signedLinSym (flipSigns u) (flipSigns (flipSigns u)) =
                  flipSigns (thueMorseSigned k (3 * mag)) := by
        rw [hzip_flip u (flipSigns u), zip_self_flip_eq k mag]
      change zipOp signedLinSym (appM u (flipSigns u)) (flipSigns (appM u (flipSigns u))) =
             appM (thueMorseSigned k (3 * mag)) (flipSigns (thueMorseSigned k (3 * mag)))
      rw [hflip_app, hzip_app u (flipSigns u) (flipSigns u) (flipSigns (flipSigns u)) (hflen u).symm,
          hbot, zip_self_flip_eq k mag]

private theorem butterfly_nonempty : ∀ (k mag : Nat),
    ∃ y ys, butterflyFwd signedLinSym k (thueMorseSigned k mag) = y :: ys
  | 0, mag => ⟨(false, mag), [], rfl⟩
  | k + 1, mag => by
      have ⟨y, ys, hy⟩ := butterfly_nonempty k mag
      let u := thueMorseSigned k mag
      have hu : lenM u = 2 ^ k := thueMorse_len k mag
      change ∃ z zs, appM (butterflyFwd signedLinSym k (takeM (2 ^ k) (appM u (flipSigns u)))) _ = z :: zs
      rw [takeM_app_exact (2 ^ k) u _ hu, hy]
      exact ⟨y, appM ys _, rfl⟩

/-- Theorem 2 (Exact 3^k Sharpness Attainment by Prouhet-Thue-Morse Unit Vector {-1, +1}^(2^k)). -/
theorem thueMorse_attains_butterfly_3_pow_k : ∀ (k mag : Nat),
    lastMag (butterflyFwd signedLinSym k (thueMorseSigned k mag)) = 3 ^ k * mag
  | 0, mag => (Nat.one_mul mag).symm
  | k + 1, mag => by
      let u := thueMorseSigned k mag
      have hu : lenM u = 2 ^ k := thueMorse_len k mag
      change lastMag (appM (butterflyFwd signedLinSym k (takeM (2 ^ k) (appM u (flipSigns u))))
                           (butterflyFwd signedLinSym k (zipOp signedLinSym
                             (takeM (2 ^ k) (appM u (flipSigns u)))
                             (dropM (2 ^ k) (appM u (flipSigns u)))))) = 3 ^ (k + 1) * mag
      rw [takeM_app_exact (2 ^ k) u _ hu, dropM_app_exact (2 ^ k) u _ hu, zip_self_flip_eq k mag,
          lastMag_app_nonempty _ _ (butterfly_nonempty k (3 * mag)),
          thueMorse_attains_butterfly_3_pow_k k (3 * mag), ← nMulAssoc (3 ^ k) 3 mag, ← Nat.pow_succ 3 k]

def altSigned : Bool -> Nat -> Nat -> List (Bool × Nat)
  | _, _, 0 => []
  | s, mag, n + 1 => (s, mag) :: altSigned (Bool.not s) mag n

def diffStepSym : List (Bool × Nat) -> List (Bool × Nat)
  | [] => []
  | [_] => []
  | a :: b :: rest => signedLinSym a b :: diffStepSym (b :: rest)

def pyramidApexLast : Nat -> List (Bool × Nat) -> Nat
  | 0, [] => 0
  | 0, x :: _ => x.2
  | n + 1, v => pyramidApexLast n (diffStepSym v)

private theorem diffStepSym_alt : ∀ (n : Nat) (s : Bool) (mag : Nat),
    diffStepSym (altSigned s mag (n + 1)) = altSigned s (3 * mag) n
  | 0, _, _ => rfl
  | n + 1, s, mag => by
      have h1 : signedLinSym (s, mag) (Bool.not s, mag) = (s, 3 * mag) := by
        unfold signedLinSym
        have hb : Bool.beq s (Bool.not s) = false := by cases s <;> rfl
        rw [hb]; change (s, 2 * mag + mag) = (s, 3 * mag); rw [← threeMulSplit mag]
      change signedLinSym (s, mag) (Bool.not s, mag) :: diffStepSym (altSigned (Bool.not s) mag (n + 1)) = _
      rw [h1, diffStepSym_alt n (Bool.not s) mag]; rfl

/-- Theorem 3 (Exact 3^(d - 1) Exponential Amplification of Sequential Sierpinski on {-1, +1}^d). -/
theorem sequential_sierpinski_exponential_3_pow_blowup :
    ∀ (n : Nat) (s : Bool) (mag : Nat),
      pyramidApexLast n (altSigned s mag (n + 1)) = 3 ^ n * mag
  | 0, _, mag => (Nat.one_mul mag).symm
  | n + 1, s, mag => by
      change pyramidApexLast n (diffStepSym (altSigned s mag (n + 2))) = 3 ^ (n + 1) * mag
      rw [diffStepSym_alt (n + 1) s mag,
          sequential_sierpinski_exponential_3_pow_blowup n s (3 * mag),
          ← nMulAssoc (3 ^ n) 3 mag, ← Nat.pow_succ 3 n]

end SymmetricSpaceTangentConditioning
end PaperLXII
