import Test262LexicalUpdateArray

/-!
Only a first iteration can happen. The parent environment is restored before closing. A const assignment fails in the body even in a non-strict callback, and neither branch processes another entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalUpdate
open LexicalInit (Site Store Chain bind reserve install)
open ForOf.Lexical (num Atom)
open GeneratorMeta (repack)

def first (iterate : Bool) (a b c : Nat) :=
  if iterate then item a b c else key a b c

def initialValue (iterate : Bool) (a : Nat) : Atom :=
  if iterate then num a else .primitive (.text [48])

theorem head_value (iterate a b c) :
    first iterate a b c = some (initialValue iterate a) := by
  cases iterate with
  | true => exact (distinct_operands a b c).2
  | false => exact (distinct_operands a b c).1

structure Result where
  restored : Chain
  heap : Store
  exit : ForOf.Exit
  counts : Counts

def leave (iterate : Bool) (parent : Chain) (t : Store) (reason : ForOf.Exit)
    (counts : Counts) : Option Result := do
  let outer := parent
  let (out,totals) ← finish iterate (reason.fill (some .undef)) counts
  pure ⟨outer,t,out,totals⟩

def loop (strict iterate : Bool) (a b c : Nat) (i : Site) (parent : Chain) (s : Store)
    (counts : Counts) : Option Result := do
  let x ← first iterate a b c
  let t ← install i x (reserve i true s)
  let (.error (.immutable _),u) ← post strict (bind i true parent) t | none
  leave iterate parent u (.raised .typeError) counts

def totals (iterate : Bool) (counts : Counts) :=
  if iterate then {counts with lookups := counts.lookups+1} else counts

theorem closed (iterate parent t counts) :
    leave iterate parent t (.raised .typeError) counts =
      some ⟨parent,t,.raised .typeError,totals iterate counts⟩ := by
  cases iterate with
  | false => exact repack (no_close _ _) rfl
  | true => exact repack (iterator_close _ _) rfl

theorem iteration (strict iterate : Bool) (a b c i parent s counts)
    (ok : Computes (initialValue iterate a)) :
    loop strict iterate a b c i parent s counts =
      some ⟨parent,active i true (initialValue iterate a) s,.raised .typeError,totals iterate counts⟩ := by
  obtain ⟨init,raised,_⟩ := assigned i parent s strict _ ok
  exact repack (head_value iterate a b c) (repack init (repack raised (closed ..)))

theorem enumerated (strict a b c i env s counts) :
    loop strict false a b c i env s counts =
      some ⟨env,active i true (.primitive (.text [48])) s,.raised .typeError,counts⟩ :=
  iteration strict false a b c i env s counts zero_ready

theorem iterated (strict b c i env s counts) :
    loop strict true 1 b c i env s counts =
      some ⟨env,active i true (num 1) s,.raised .typeError,
        {counts with lookups := counts.lookups+1}⟩ :=
  iteration strict true 1 b c i env s counts one_ready

end JsProof.Test262.LexicalUpdate
