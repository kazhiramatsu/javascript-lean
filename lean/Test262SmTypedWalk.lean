import Test262SmTypedWalkRead

/-!
Tie the selected strict and non-strict goals to the caller bytes and all constructor checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedWalk
open JsProof.Test262.Runtime (Tokens)

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

open Objects.Iteration
open Objects.TypedArrays.Iter (Row)

/-- Each component below is a separate kernel goal. Success in all components
    reconstructs the former single check for arbitrary input and consumes four
    complete spreads, three live iterator rows, and an explicit done record. -/
def layoutOk (p : Program) : Bool :=
  decide (p.arity = 0 ∧ p.name = GeneratorMeta.ascii (label p.kind) ∧
    p.spreads.length = 4 ∧ (p.direct.actual p.kind).length = 3 ∧
    p.direct.expected.length = 3)

def inspectAt {α : Type} : List α → Nat → Option α
  | [],_ => none
  | x::_,0 => some x
  | _::xs,n+1 => inspectAt xs n

def spreadAt (k : Indexed.Kind) (samples : List Sample) (i : Nat) : Bool :=
  match inspectAt samples i with
  | some s => checkSample k s
  | none => false

def rowAt (actual expected : List Row) (i : Nat) : Bool :=
  checked (result (inspectAt actual i)) (result (inspectAt expected i))

theorem all_spreads {k xs} (n : List.length xs = 4)
    (a : spreadAt k xs 0 = true) (b : spreadAt k xs 1 = true)
    (c : spreadAt k xs 2 = true) (d : spreadAt k xs 3 = true) :
    xs.all (checkSample k) = true := by
  match xs with
  | [_,_,_,_] =>
    rw [List.all_cons,Bool.and_eq_true,List.all_cons,Bool.and_eq_true,
      List.all_cons,Bool.and_eq_true,List.all_cons,Bool.and_eq_true]
    exact ⟨a,b,c,d,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => cases n

theorem three_rows {xs : List Row} (n : xs.length = 3) :
    ∃ a b c, xs = [a,b,c] := by
  match xs with
  | [a,b,c] => exact ⟨a,b,c,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => cases n

theorem all_rows {xs ys : List Row} (nx : xs.length = 3) (ny : ys.length = 3)
    (a : rowAt xs ys 0 = true) (b : rowAt xs ys 1 = true)
    (c : rowAt xs ys 2 = true) (d : rowAt xs ys 3 = true) :
    manual xs ys = true := by
  obtain ⟨_,_,_,rfl⟩ := three_rows nx
  obtain ⟨_,_,_,rfl⟩ := three_rows ny
  rw [manual,Bool.and_eq_true,manual,Bool.and_eq_true,manual,Bool.and_eq_true,manual]
  exact ⟨a,b,c,d⟩

def sampleAt (p : Program) := spreadAt p.kind p.spreads
def live (p : Program) := checkInput p.direct.input
def stepAt (p : Program) := rowAt (p.direct.actual p.kind) p.direct.expected
def outbound (p : Program) := checkSample p.kind p.across
def inbound (p : Program) := toStringOk p.kind p.into p.text

theorem assembled {p : Program} (layout : layoutOk p = true)
    (s0 : sampleAt p 0 = true) (s1 : sampleAt p 1 = true)
    (s2 : sampleAt p 2 = true) (s3 : sampleAt p 3 = true)
    (base : live p = true)
    (r0 : stepAt p 0 = true) (r1 : stepAt p 1 = true)
    (r2 : stepAt p 2 = true) (done : stepAt p 3 = true)
    (outside : outbound p = true) (inside : inbound p = true) :
    approved p = true := by
  obtain ⟨arity,name,n,nx,ny⟩ := of_decide_eq_true layout
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨arity,name⟩, all_spreads n s0 s1 s2 s3⟩,base⟩,
    all_rows nx ny r0 r1 r2 done⟩,outside⟩,inside⟩

end JsProof.Test262.SmTypedWalk
