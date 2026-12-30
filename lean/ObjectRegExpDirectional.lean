import ObjectRegExpDirectionCapture

/-! Compile assertions in their own direction. Concatenation changes
order in backwards matching. Source-order alternatives, group labels
and greedy preferences remain unchanged. Only the first successful
inner match can supply captures to the enclosing continuation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

namespace JsProof.Objects.RegExpDirections
open Values (Text)
open RegExpCore (Cursor Matcher Continue Forward Before Repeat)
open RegExpContext (Modes Mark consume consume_iff)


inductive Term where
  | empty
  | one (c : RegExpCore.Class)
  | dot
  | mark (a : Mark)
  | back (i : Nat)
  | seq (left right : Term)
  | alt (left right : Term)
  | group (i : Nat) (p : Term)
  | look (way : Dir) (positive : Bool) (p : Term)
  | times (lo : Nat) (hi : Option Nat) (greedy : Bool) (p : Term)
  deriving Lean.ToExpr, Repr, DecidableEq

def Term.slots : Term → List Nat
  | .empty | .one _ | .dot | .mark _ | .back _ => []
  | .seq p q | .alt p q => p.slots ++ q.slots
  | .group i p => i :: p.slots
  | .look _ _ p | .times _ _ _ p => p.slots

def Term.upper : Term → Nat
  | .empty | .one _ | .dot | .mark _ => 0
  | .back i => i
  | .group _ p | .look _ _ p | .times _ _ _ p => p.upper
  | .seq p q | .alt p q => max p.upper q.upper

def concatenate : Dir → Matcher → Matcher → Matcher
  | .forward => RegExpCore.sequence
  | .backward => fun first second => RegExpCore.sequence second first

def compile (s : Text) (m : Modes) : Dir → Term → Matcher
  | _,.empty => RegExpCore.epsilon
  | _,.one c => RegExpCore.character (c.accepts m.fold)
  | _,.dot => RegExpCore.character (RegExpUnit.Atom.dot m.allLines).accept
  | d,.mark a => anchor s d m.multi a
  | d,.back i => reference d m.fold i
  | d,.seq p q => concatenate d (compile s m d p) (compile s m d q)
  | d,.alt p q => RegExpCore.either (compile s m d p) (compile s m d q)
  | d,.group i p => capture d i (compile s m d p)
  | d,.look way yes p =>
      RegExpContext.peek yes (fun x k => compile s m way p (align s d way x) k)
  | d,.times lo hi g p => (Repeat.mk (compile s m d p) p.slots g).run lo hi

theorem compiled (s : Text) (m : Modes) (d : Dir) (p : Term) : Forward (compile s m d p) := by
  induction p generalizing d with
  | empty => exact RegExpCore.empty_forward
  | one => exact RegExpCore.character_forward _
  | dot => exact RegExpCore.character_forward _
  | mark a => exact anchored _ _ _ _
  | back => exact referenced _ _ _
  | seq p q h g =>
    cases d with
    | forward => exact (h _).sequence (g _)
    | backward => exact (g _).sequence (h _)
  | alt _ _ h g => exact (h d).either (g d)
  | group _ _ body => exact captured (body d) _ _
  | look => exact RegExpContext.peek_forward _ _
  | times lo hi g p body =>
    exact Repeat.forward (r := ⟨compile s m d p,p.slots,g⟩) (body d) lo hi

theorem consumed (start : Aligned s d x) (hit : compile s m d p x some = some y) :
    Aligned s d y ∧ Before x y := by
  obtain ⟨z,next,result⟩ := (compiled ..).success _ _ _ hit
  cases result
  exact ⟨start.after next,next⟩

theorem commit_assertion (hit : compile s m way p (align s d way x) some = some y) (k : Continue) :
    compile s m d (.look way true p) x k = k (RegExpContext.reset x y) ∧
    compile s m d (.look way false p) x k = none :=
  ⟨RegExpContext.positive (m := fun x c => compile s m way p (align s d way x) c) hit k,
   RegExpContext.negative_refuses (m := fun x c => compile s m way p (align s d way x) c) hit k⟩

theorem negative (miss : compile s m way p (align s d way x) some = none) (k : Continue) :
    compile s m d (.look way false p) x k = k x :=
  RegExpContext.negative (m := fun x c => compile s m way p (align s d way x) c) miss k

end JsProof.Objects.RegExpDirections
