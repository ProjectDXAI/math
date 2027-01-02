/-
Paper LXI Standalone Leaf 8: Universal Non-Linear Carry-Firewall Extinction
and Multi-Block Weighted Spring-Scale Linearization.

Zero explicit imports (Lean 4.37.1 Init prelude only), zero sorry, zero axiom,
literal [] axiom footprint across all 5 checkers.
-/

namespace PaperLXI
namespace CarryFirewallSpringScaleLinearization

def b2n : Bool -> Nat
  | false => 0
  | true => 1

def lenB : List Bool -> Nat
  | [] => 0
  | _ :: xs => lenB xs + 1

def appB : List Bool -> List Bool -> List Bool
  | [], ys => ys
  | x :: xs, ys => x :: appB xs ys

def repB : Nat -> Bool -> List Bool
  | 0, _ => []
  | n + 1, b => b :: repB n b

private theorem appB_assoc : ∀ (xs ys zs : List Bool),
    appB (appB xs ys) zs = appB xs (appB ys zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (appB_assoc xs ys zs)

private theorem lenB_rep : ∀ (n : Nat) (b : Bool), lenB (repB n b) = n
  | 0, _ => rfl
  | n + 1, b => congrArg (· + 1) (lenB_rep n b)

def rippleCarriesEq : List Bool -> List Bool -> Bool -> Nat
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | a :: as, b :: bs, c =>
      let cOut := (a && b) || (c && xor a b)
      b2n cOut + rippleCarriesEq as bs cOut

/-- Theorem 1 (Universal Carry-Firewall Additive Decoupling Across Simultaneous Zero Bits). -/
theorem carry_firewall_additive_decoupling :
    ∀ (v_lo w_lo v_hi w_hi : List Bool) (c : Bool),
      lenB v_lo = lenB w_lo ->
      rippleCarriesEq (appB v_lo (false :: v_hi)) (appB w_lo (false :: w_hi)) c =
        rippleCarriesEq v_lo w_lo c + rippleCarriesEq v_hi w_hi false
  | [], [], _, _, c, _ => by cases c <;> rfl
  | [], _ :: _, _, _, _, h => False.elim (Nat.noConfusion h)
  | _ :: _, [], _, _, _, h => False.elim (Nat.noConfusion h)
  | a :: as, b :: bs, v_hi, w_hi, c, h => by
      have hlen : lenB as = lenB bs := Nat.succ.inj h
      let cOut := (a && b) || (c && xor a b)
      change b2n cOut + rippleCarriesEq (appB as (false :: v_hi)) (appB bs (false :: w_hi)) cOut =
             (b2n cOut + rippleCarriesEq as bs cOut) + rippleCarriesEq v_hi w_hi false
      rw [carry_firewall_additive_decoupling as bs v_hi w_hi cOut hlen, Nat.add_assoc]

/-- Theorem 2 (Exact Carry Cascade Length Across a Contiguous Ones-Run Terminated by Firewall). -/
theorem ones_run_carry_propagation : ∀ (r : Nat) (c : Bool),
    rippleCarriesEq (appB (repB r true) [false]) (appB (repB r false) [false]) c =
      cond c r 0
  | 0, c => by cases c <;> rfl
  | r + 1, c => by
      cases c with
      | false =>
          change 0 + rippleCarriesEq (appB (repB r true) [false]) (appB (repB r false) [false]) false = 0
          rw [Nat.zero_add, ones_run_carry_propagation r false]; rfl
      | true =>
          change 1 + rippleCarriesEq (appB (repB r true) [false]) (appB (repB r false) [false]) true = r + 1
          rw [ones_run_carry_propagation r true]
          exact Nat.add_comm 1 r

def blockData (x : Bool) (r : Nat) : List Bool :=
  appB (x :: repB r true) [false]

def blockProbe (sel : Bool) (r : Nat) : List Bool :=
  appB (sel :: repB r false) [false]

/-- Theorem 3 (Exact Single-Block Spring-Scale Impulse Response (r + 1) * (x && sel)). -/
theorem single_block_core_carries (x sel : Bool) (r : Nat) :
    rippleCarriesEq (x :: repB r true) (sel :: repB r false) false =
      (r + 1) * b2n (x && sel) := by
  have hlen : lenB (x :: repB r true) = lenB (sel :: repB r false) := by
    change lenB (repB r true) + 1 = lenB (repB r false) + 1
    rw [lenB_rep, lenB_rep]
  have hdec := carry_firewall_additive_decoupling (x :: repB r true) (sel :: repB r false) [] [] false hlen
  rw [show rippleCarriesEq [] [] false = 0 from rfl, Nat.add_zero] at hdec
  rw [← hdec]
  let c1 := (x && sel) || (false && xor x sel)
  have hc1 : c1 = (x && sel) := by dsimp [c1]; cases x <;> cases sel <;> rfl
  change b2n c1 + rippleCarriesEq (appB (repB r true) [false]) (appB (repB r false) [false]) c1 =
         (r + 1) * b2n (x && sel)
  rw [hc1, ones_run_carry_propagation r (x && sel)]
  cases (x && sel) with
  | false => rfl
  | true => change 1 + r = (r + 1) * 1; rw [Nat.mul_one, Nat.add_comm 1 r]

def concatBlockData : List (Bool × Nat × Bool) -> List Bool
  | [] => []
  | item :: rest => appB (blockData item.1 item.2.1) (concatBlockData rest)

def concatBlockProbes : List (Bool × Nat × Bool) -> List Bool
  | [] => []
  | item :: rest => appB (blockProbe item.2.2 item.2.1) (concatBlockProbes rest)

def weightedSpringScaleSum : List (Bool × Nat × Bool) -> Nat
  | [] => 0
  | item :: rest => (item.2.1 + 1) * b2n (item.1 && item.2.2) + weightedSpringScaleSum rest

/-- Theorem 4 (Universal Multi-Block Spring-Scale Linearization Across M Firewall Blocks). -/
theorem multi_block_spring_scale_linearization :
    ∀ (blocks : List (Bool × Nat × Bool)),
      rippleCarriesEq (concatBlockData blocks) (concatBlockProbes blocks) false =
        weightedSpringScaleSum blocks
  | [] => rfl
  | item :: rest => by
      unfold concatBlockData concatBlockProbes weightedSpringScaleSum blockData blockProbe
      rw [appB_assoc (item.1 :: repB item.2.1 true) [false] (concatBlockData rest),
          appB_assoc (item.2.2 :: repB item.2.1 false) [false] (concatBlockProbes rest)]
      have hlen : lenB (item.1 :: repB item.2.1 true) = lenB (item.2.2 :: repB item.2.1 false) := by
        change lenB (repB item.2.1 true) + 1 = lenB (repB item.2.1 false) + 1
        rw [lenB_rep, lenB_rep]
      change rippleCarriesEq
               (appB (item.1 :: repB item.2.1 true) (false :: concatBlockData rest))
               (appB (item.2.2 :: repB item.2.1 false) (false :: concatBlockProbes rest)) false = _
      rw [carry_firewall_additive_decoupling _ _ _ _ false hlen,
          single_block_core_carries item.1 item.2.2 item.2.1,
          multi_block_spring_scale_linearization rest]

end CarryFirewallSpringScaleLinearization
end PaperLXI
