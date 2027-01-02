/-
Paper LXII Standalone Leaf 2: Stage-Reversed Non-Abelian Butterfly Bijection
and Logarithmic Circuit Nesting Depth Over Arbitrary Left-Involutive Magmas.

Zero explicit imports (Lean 4.37.1 Init prelude only), zero sorry, zero axiom,
literal [] axiom footprint across all 5 checkers.
-/

namespace PaperLXII
namespace NonAbelianButterflyBijection

private theorem nTwoMul (n : Nat) : 2 * n = n + n := by
  rw [Nat.mul_comm 2 n, Nat.mul_add n 1 1, Nat.mul_one]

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

private theorem appM_take_drop {M : Type} : ∀ (n : Nat) (v : List M),
    appM (takeM n v) (dropM n v) = v
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (x :: ·) (appM_take_drop n xs)

private theorem takeM_dropM_half_len {M : Type} : ∀ (n m : Nat) (v : List M),
    lenM v = n + m -> lenM (takeM n v) = n ∧ lenM (dropM n v) = m
  | 0, _, _, h => by rw [Nat.zero_add] at h; exact ⟨rfl, h⟩
  | n + 1, m, [], h => by
      rw [Nat.add_assoc n 1 m, Nat.add_comm 1 m, ← Nat.add_assoc n m 1] at h
      exact False.elim (Nat.noConfusion h)
  | n + 1, m, _ :: xs, h => by
      rw [Nat.add_assoc n 1 m, Nat.add_comm 1 m, ← Nat.add_assoc n m 1] at h
      have ⟨h1, h2⟩ := takeM_dropM_half_len n m xs (Nat.succ.inj h)
      exact ⟨congrArg (· + 1) h1, h2⟩

private theorem zipOp_len {M : Type} (op : M -> M -> M) :
    ∀ (xs ys : List M), lenM xs = lenM ys -> lenM (zipOp op xs ys) = lenM xs
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim (Nat.noConfusion h)
  | _ :: _, [], h => False.elim (Nat.noConfusion h)
  | _ :: xs, _ :: ys, h => congrArg (· + 1) (zipOp_len op xs ys (Nat.succ.inj h))

private theorem zipOp_cancel {M : Type} (op : M -> M -> M)
    (hcancel : ∀ a b : M, op a (op a b) = b) :
    ∀ (xs ys : List M), lenM xs = lenM ys -> zipOp op xs (zipOp op xs ys) = ys
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim (Nat.noConfusion h)
  | _ :: _, [], h => False.elim (Nat.noConfusion h)
  | a :: xs, b :: ys, h => by
      change op a (op a b) :: zipOp op xs (zipOp op xs ys) = b :: ys
      rw [hcancel a b, zipOp_cancel op hcancel xs ys (Nat.succ.inj h)]

def butterflyFwd {M : Type} (op : M -> M -> M) : Nat -> List M -> List M
  | 0, v => v
  | k + 1, v =>
      let L := takeM (2 ^ k) v
      let R := dropM (2 ^ k) v
      appM (butterflyFwd op k L) (butterflyFwd op k (zipOp op L R))

def butterflyInv {M : Type} (op : M -> M -> M) : Nat -> List M -> List M
  | 0, w => w
  | k + 1, w =>
      let L := butterflyInv op k (takeM (2 ^ k) w)
      let R' := butterflyInv op k (dropM (2 ^ k) w)
      appM L (zipOp op L R')

private theorem pow2_split (k : Nat) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  rw [Nat.pow_succ 2 k, Nat.mul_comm (2 ^ k) 2, nTwoMul]

private theorem butterflyFwd_len {M : Type} (op : M -> M -> M) :
    ∀ (k : Nat) (v : List M), lenM v = 2 ^ k -> lenM (butterflyFwd op k v) = 2 ^ k
  | 0, _, h => h
  | k + 1, v, h => by
      rw [pow2_split k] at h
      have ⟨hL, hR⟩ := takeM_dropM_half_len (2 ^ k) (2 ^ k) v h
      have hZ : lenM (zipOp op (takeM (2 ^ k) v) (dropM (2 ^ k) v)) = 2 ^ k := by
        rw [zipOp_len op _ _ (hL.trans hR.symm)]; exact hL
      change lenM (appM (butterflyFwd op k (takeM (2 ^ k) v))
                        (butterflyFwd op k (zipOp op (takeM (2 ^ k) v) (dropM (2 ^ k) v)))) = 2 ^ (k + 1)
      rw [lenM_app, butterflyFwd_len op k _ hL, butterflyFwd_len op k _ hZ, ← pow2_split k]

private theorem butterflyInv_len {M : Type} (op : M -> M -> M) :
    ∀ (k : Nat) (w : List M), lenM w = 2 ^ k -> lenM (butterflyInv op k w) = 2 ^ k
  | 0, _, h => h
  | k + 1, w, h => by
      rw [pow2_split k] at h
      have ⟨h1, h2⟩ := takeM_dropM_half_len (2 ^ k) (2 ^ k) w h
      let L := butterflyInv op k (takeM (2 ^ k) w)
      let R' := butterflyInv op k (dropM (2 ^ k) w)
      have hL : lenM L = 2 ^ k := butterflyInv_len op k _ h1
      have hR : lenM R' = 2 ^ k := butterflyInv_len op k _ h2
      change lenM (appM L (zipOp op L R')) = 2 ^ (k + 1)
      rw [lenM_app, zipOp_len op L R' (hL.trans hR.symm), hL, ← pow2_split k]

/-- Theorem 1 (Exact Non-Abelian Butterfly Bijection Over Any Left-Involutive Magma). -/
theorem nonabelian_butterfly_bijection {M : Type} (op : M -> M -> M)
    (hcancel : ∀ a b : M, op a (op a b) = b) :
    ∀ (k : Nat) (v : List M), lenM v = 2 ^ k ->
      butterflyInv op k (butterflyFwd op k v) = v ∧
      butterflyFwd op k (butterflyInv op k v) = v
  | 0, _, _ => ⟨rfl, rfl⟩
  | k + 1, v, h => by
      rw [pow2_split k] at h
      have ⟨hL, hR⟩ := takeM_dropM_half_len (2 ^ k) (2 ^ k) v h
      refine ⟨?_, ?_⟩
      · let L := takeM (2 ^ k) v
        let R := dropM (2 ^ k) v
        have hZ : lenM (zipOp op L R) = 2 ^ k := by
          rw [zipOp_len op L R (hL.trans hR.symm)]; exact hL
        let fL := butterflyFwd op k L
        let fR := butterflyFwd op k (zipOp op L R)
        have hfL : lenM fL = 2 ^ k := butterflyFwd_len op k L hL
        change appM (butterflyInv op k (takeM (2 ^ k) (appM fL fR)))
                    (zipOp op (butterflyInv op k (takeM (2 ^ k) (appM fL fR)))
                              (butterflyInv op k (dropM (2 ^ k) (appM fL fR)))) = v
        rw [takeM_app_exact (2 ^ k) fL fR hfL, dropM_app_exact (2 ^ k) fL fR hfL,
            (nonabelian_butterfly_bijection op hcancel k L hL).1,
            (nonabelian_butterfly_bijection op hcancel k (zipOp op L R) hZ).1,
            zipOp_cancel op hcancel L R (hL.trans hR.symm)]
        exact appM_take_drop (2 ^ k) v
      · let iL := butterflyInv op k (takeM (2 ^ k) v)
        let iR := butterflyInv op k (dropM (2 ^ k) v)
        have hiL : lenM iL = 2 ^ k := butterflyInv_len op k _ hL
        have hiR : lenM iR = 2 ^ k := butterflyInv_len op k _ hR
        let Z := zipOp op iL iR
        change appM (butterflyFwd op k (takeM (2 ^ k) (appM iL Z)))
                    (butterflyFwd op k (zipOp op (takeM (2 ^ k) (appM iL Z))
                                                 (dropM (2 ^ k) (appM iL Z)))) = v
        rw [takeM_app_exact (2 ^ k) iL Z hiL, dropM_app_exact (2 ^ k) iL Z hiL,
            zipOp_cancel op hcancel iL iR (hiL.trans hiR.symm),
            (nonabelian_butterfly_bijection op hcancel k _ hL).2,
            (nonabelian_butterfly_bijection op hcancel k _ hR).2]
        exact appM_take_drop (2 ^ k) v

def depthOp (d1 d2 : Nat) : Nat := cond (Nat.ble d1 d2) d2 d1 + 1

def AllLe (B : Nat) : List Nat -> Prop
  | [] => True
  | x :: xs => x <= B ∧ AllLe B xs

private theorem allLe_app (B : Nat) : ∀ (xs ys : List Nat),
    AllLe B xs -> AllLe B ys -> AllLe B (appM xs ys)
  | [], _, _, hy => hy
  | _ :: xs, ys, ⟨hx, hxs⟩, hy => ⟨hx, allLe_app B xs ys hxs hy⟩

private theorem allLe_mono {B1 B2 : Nat} (hle : B1 <= B2) : ∀ (xs : List Nat), AllLe B1 xs -> AllLe B2 xs
  | [], _ => True.intro
  | _ :: xs, ⟨hx, hxs⟩ => ⟨Nat.le_trans hx hle, allLe_mono hle xs hxs⟩

private theorem allLe_take (B : Nat) : ∀ (n : Nat) (xs : List Nat), AllLe B xs -> AllLe B (takeM n xs)
  | 0, _, _ => True.intro
  | _ + 1, [], _ => True.intro
  | n + 1, _ :: xs, ⟨hx, hxs⟩ => ⟨hx, allLe_take B n xs hxs⟩

private theorem allLe_drop (B : Nat) : ∀ (n : Nat) (xs : List Nat), AllLe B xs -> AllLe B (dropM n xs)
  | 0, _, h => h
  | _ + 1, [], _ => True.intro
  | n + 1, _ :: xs, ⟨_, hxs⟩ => allLe_drop B n xs hxs

private theorem allLe_zip (B : Nat) : ∀ (xs ys : List Nat),
    AllLe B xs -> AllLe B ys -> AllLe (B + 1) (zipOp depthOp xs ys)
  | [], _, _, _ => True.intro
  | _ :: _, [], _, _ => True.intro
  | x :: xs, y :: ys, ⟨hx, hxs⟩, ⟨hy, hys⟩ => by
      refine ⟨?_, allLe_zip B xs ys hxs hys⟩
      unfold depthOp
      cases Nat.ble x y with
      | true => exact Nat.succ_le_succ hy
      | false => exact Nat.succ_le_succ hx

/-- Theorem 2 (Logarithmic Circuit Nesting Depth <= base + k Across All 2^k Outputs). -/
theorem butterfly_max_depth_le : ∀ (k base : Nat) (v : List Nat),
    AllLe base v -> AllLe (base + k) (butterflyFwd depthOp k v)
  | 0, _, _, hv => hv
  | k + 1, base, v, hv => by
      have hL := allLe_take base (2 ^ k) v hv
      have hR := allLe_drop base (2 ^ k) v hv
      have hZ := allLe_zip base _ _ hL hR
      have ihL := butterfly_max_depth_le k base _ hL
      have ihR := butterfly_max_depth_le k (base + 1) _ hZ
      have heq : (base + 1) + k = base + (k + 1) := by
        rw [Nat.add_assoc base 1 k, Nat.add_comm 1 k, ← Nat.add_assoc base k 1]
      rw [heq] at ihR
      exact allLe_app (base + (k + 1)) _ _ (allLe_mono (Nat.le_succ (base + k)) _ ihL) ihR

end NonAbelianButterflyBijection
end PaperLXII
