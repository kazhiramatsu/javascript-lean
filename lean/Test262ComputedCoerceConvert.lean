import Test262ComputedCoerceHooks

/-!
The ordinary path checks absence of the symbol hook. A null toString is non-callable and forces the next lookup. An accepted conversion has exactly one fresh call record and that method's actual primitive return value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedCoerce
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open Classes.WithComputed (Prim)
open ComputedOrder (Site Frame ValueDef Probe)
open ComputedAccess (fold Steps fold_iff)
open JsProof.Test262.Runtime (Tokens Lexeme)

open Objects.Conversion (Hint Ordinary Attempts ordinary_iff valueOfKey toStringKey)
open Classes.WithComputed (keyOf)

def plain (h : Store) (who : ObjectId) : Bool :=
  match get h who (.symbol 0) with
  | some (.normal (.primitive .undef),_) => true
  | _ => false

theorem absent {h who} (ok : plain h who = true) :
    ops.get h who (.symbol 0) = some (.normal .undef,h) := by
  change get h who (.symbol 0) = _
  unfold plain get at *
  cases hit : Objects.search h who (.symbol 0) h.nodes.length with
  | none => rw [hit] at ok; cases ok
  | some found =>
    rw [hit] at ok
    cases found with
    | none => rfl
    | some prop =>
      obtain ⟨owner,d⟩ := prop
      cases d with
      | accessor => cases ok
      | data v _ _ _ =>
        cases v with
        | object | symbol => cases ok
        | primitive x => cases x <;> first | rfl | cases ok

def converted (h : Store) (who : ObjectId) : Option (Objects.Outcome State V) :=
  if plain h who then Objects.Conversion.ordinary ops h who .string else none

theorem converted_iff {h who result} :
    converted h who = some result ↔
      plain h who = true ∧ Ordinary ops h who .string result := by
  cases missing : plain h who with
  | true => simp only [converted,missing,ite_true,ordinary_iff,true_and]
  | false => simp only [converted,missing,Bool.false_eq_true,ite_false,reduceCtorEq,false_and]

theorem exotic {h who result} (ok : converted h who = some result) :
    Objects.Conversion.Exotic.FromObject ops 0 h who (some .string) result := by
  obtain ⟨missing,ran⟩ := converted_iff.mp ok
  exact .fallback (absent missing) rfl ran

theorem conversion_order {h who v next}
    (ok : converted h who = some (.normal v,next)) :
    Attempts ops h who toStringKey (.normal (some v),next) ∨
    ∃ t, Attempts ops h who toStringKey (.normal none,t) ∧
      Attempts ops t who valueOfKey (.normal (some v),next) :=
  (converted_iff.mp ok).2.accepted

theorem null_fallback {h who result} (ok : converted h who = some result)
    (nonCallable : get h who toStringKey = some (.normal (.primitive .null),h)) :
    ∃ out, Attempts ops h who valueOfKey out ∧ Objects.Conversion.finish out = result := by
  have step := (converted_iff.mp ok).2.run
  have skipped : Attempts ops h who (Hint.string.first) (.normal none,h) :=
    .skipped nonCallable rfl
  rw [Objects.Conversion.ordinary,skipped.run] at step
  change Option.map _ (Objects.Conversion.attempt ops h who valueOfKey) = some result at step
  obtain ⟨out,used,eq⟩ := Objects.Assign.map_some step
  exact ⟨out,Objects.Conversion.attempt_iff.mp used,eq⟩

def record (h : Store) (who : ObjectId) (v : V) (after : Store) : Option Event := do
  let e::previous := after.extra.history | none
  if e.receiver = who ∧ e.before = h.extra.count ∧ v = .primitive e.returned.datum ∧
      previous = h.extra.history ∧ after.extra.count = h.extra.count+1
    then some e else none

def evaluate (keys : Keys) (h : Store) : Name → Option (Key × Store)
  | .plain s => do pure (← keyOf (.text s),h)
  | .computed second => do
    let who := keys.id second
    let (.normal v,t) ← converted h who | none
    let e ← record h who v t
    pure (← keyOf e.returned,t)

end JsProof.Test262.ComputedCoerce
