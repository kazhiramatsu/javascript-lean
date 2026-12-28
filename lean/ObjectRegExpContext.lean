import ObjectRegExpBackreference

/-! ECMA-262 (2025) §§22.2.2.3–7. A context-sensitive forward
matcher extends RegExpCore with assertions, backreferences and local
mode changes. The common continuation and repeat budget are unchanged. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpContext
open Values (Text)
open RegExpCore (Pattern Cursor Matcher Continue Forward Before Repeat)

structure Modes where
  fold : Bool := false
  multi : Bool := false
  allLines : Bool := false
  deriving DecidableEq, Repr, Lean.ToExpr

def Modes.update (original add remove : Modes) : Modes :=
  ⟨!remove.fold && (add.fold || original.fold),
   !remove.multi && (add.multi || original.multi),
   !remove.allLines && (add.allLines || original.allLines)⟩

theorem Modes.untouched (m : Modes) : m.update {} {} = m := rfl

inductive Term where
  | basic (p : Pattern)
  | dot
  | mark (a : Mark)
  | ahead (positive : Bool) (p : Term)
  | back (i : Nat)
  | seq (left right : Term)
  | alt (left right : Term)
  | group (i : Nat) (p : Term)
  | modify (add remove : Modes) (p : Term)
  | times (lo : Nat) (hi : Option Nat) (greedy : Bool) (p : Term)
  deriving Repr, Lean.ToExpr, DecidableEq

def Term.slots : Term → List Nat
  | .basic p => p.slots
  | .dot | .mark _ | .back _ => []
  | .ahead _ p | .modify _ _ p | .times _ _ _ p => p.slots
  | .seq p q | .alt p q => p.slots ++ q.slots
  | .group i p => i :: p.slots

def Term.upper : Term → Nat
  | .basic _ | .mark _ | .dot => 0
  | .back i => i
  | .ahead _ p | .modify _ _ p | .group _ p | .times _ _ _ p => p.upper
  | .seq p q | .alt p q => max p.upper q.upper

def Term.caseSensitiveOnly : Term → Bool
  | .basic _ | .dot | .back _ | .mark _ => true
  | .modify add _ p => !add.fold && p.caseSensitiveOnly
  | .ahead _ p | .group _ p | .times _ _ _ p => p.caseSensitiveOnly
  | .seq p q | .alt p q => p.caseSensitiveOnly && q.caseSensitiveOnly

def compile (s : Text) (m : Modes) : Term → Matcher
  | .basic p => RegExpCore.compile m.fold p
  | .dot => RegExpCore.character (RegExpUnit.Atom.dot m.allLines).accept
  | .mark a => a.matcher s m.multi
  | .ahead b p => peek b (compile s m p)
  | .back i => reference m.fold i
  | .seq p q => RegExpCore.sequence (compile s m p) (compile s m q)
  | .alt p q => RegExpCore.either (compile s m p) (compile s m q)
  | .group i p => RegExpCore.capture i (compile s m p)
  | .modify add remove p => compile s (m.update add remove) p
  | .times lo hi greedy p => (Repeat.mk (compile s m p) p.slots greedy).run lo hi

theorem compiled (s : Text) (m : Modes) (p : Term) : Forward (compile s m p) := by
  induction p generalizing m with
  | basic p => exact RegExpCore.compiled m.fold p
  | dot => exact RegExpCore.character_forward _
  | mark a => exact a.forward s m.multi
  | ahead => exact peek_forward _ _
  | back => exact ref_forward _ _
  | seq _ _ left right => exact (left m).sequence (right m)
  | alt _ _ left right => exact (left m).either (right m)
  | group i _ sub => exact (sub m).capture i
  | modify _ _ _ sub => exact sub _
  | times lo hi greedy p sub =>
    exact Repeat.forward (r:=⟨compile s m p,p.slots,greedy⟩) (sub m) lo hi

theorem local_scope (s : Text) (m add remove : Modes) (p q : Term)
    (x : Cursor) (k : Continue) :
    compile s m (.seq (.modify add remove p) q) x k =
      compile s (m.update add remove) p x (fun y => compile s m q y k) := rfl

theorem local_alternative (s : Text) (m add remove : Modes)
    (failed : compile s (m.update add remove) p x k = none) (q : Term) :
    compile s m (.alt (.modify add remove p) q) x k = compile s m q x k := by
  rw [compile,compile,RegExpCore.either,failed];rfl

theorem replay (s : Text) (m : Modes) (p : Term) (lo : Nat) (hi : Option Nat) (greedy : Bool)
    (x : Cursor) (k : Continue) :
    let r := Repeat.mk (compile s m p) p.slots greedy
    compile s m (.times lo hi greedy p) x k = r.frame r.run lo hi x k :=
  Repeat.equation (r:=⟨compile s m p,p.slots,greedy⟩) (compiled s m p) lo hi x k

end JsProof.Objects.RegExpContext
