import Test262StringRegExpDescriptor

/-! A complete block declares a fresh object, optionally defines
@@match and observes one predicate call. The next block starts with
the heap after the observed exception. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringRegExp
open Objects
open Values (Text)
open StringScripts (World proto)

def text (s : Text) := Objects.Value.primitive (.text s)

theorem receiver (valid : Strings.allowed s = true) (h : World) (slots : List ObjectId) :
    Strings.toText (ops slots) h (text s) = some (.normal s,h) := by
  have hit : StringScripts.codec.asText (text s) = some (.normal s) := by
    change (if Strings.allowed s then some (Objects.Completion.normal s) else none) = _
    rw [ite_eq_left valid]
  exact Strings.coerce_iff.mpr (.value (Conversion.Exotic.run_iff.mp rfl) hit)

theorem getter_ends_call {m : Strings.Search} (guarded : m.guarded = true) (valid : Strings.allowed s = true)
    (own : Own h i .throwing) (slots : List ObjectId) :
    m.run (ops slots) h (text s) [.object i] =
      some ⟨.throwValue (.object h.nodes.length),(h.allocate (proto 6)).2,
        [.text (text s) (.normal s),.regexp (.object i) (.throwValue (.object h.nodes.length))]⟩ :=
  Strings.Search.bad_regexp (m:=m) (x:=text s) (p:=.undef) guarded rfl
    (receiver valid h slots) (getter_preempts own slots)

theorem rejection_ends_call {m : Strings.Search} (guarded : m.guarded = true) (valid : Strings.allowed s = true)
    (matchFound : (ops slots).isRegExp h (.object i) = some (.normal true,h)) :
    m.run (ops slots) h (text s) [.object i] =
      some ⟨.typeError,h,[.text (text s) (.normal s),.regexp (.object i) (.normal true)]⟩ :=
  Strings.Search.reject_regexp (m:=m) (x:=text s) (p:=.undef) guarded rfl
    (receiver valid h slots) matchFound

structure Block where
  source : Literal
  change : Option Attribute
  method : Strings.Search
  subject : Text
  expected : StringScripts.Expected
  deriving Repr, Lean.ToExpr

abbrev Program := List Block

def step (r : Realm) (b : Block) : Option Realm := do
  if b.method.guarded then
    let (i,t) := create r b.source
    let u ← patch t.heap i b.change
    let out ← b.method.run (ops t.slots) u (text b.subject) [.object i]
    if b.expected.test out then return ⟨out.heap,t.slots⟩ else none
  else none

def Step (r : Realm) (b : Block) (final : Realm) : Prop :=
  let (i,t) := create r b.source
  b.method.guarded = true ∧ r.heap.node i = none ∧ t.heap.node i = some b.source.node ∧
    ∃ u out, Patched t.heap i b.change u ∧
      Strings.Executes (ops t.slots) u (b.method.plan (text b.subject) [.object i]) out ∧
      Strings.Effects (ops t.slots) u out.events out.result out.heap ∧
      StringScripts.Observed out b.expected ∧ final = ⟨out.heap,t.slots⟩

theorem step_sound (ok : step r b = some final) : Step r b final := by
  rw [step] at ok
  split at ok
  next guarded =>
    obtain ⟨u,prepared,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨out,ran,done⟩ := Assign.bind_some_iff.mp rest
    split at done
    next yes =>
      cases done
      have executed := Strings.run_iff.mp ran
      exact ⟨guarded,(fresh r b.source).1,(fresh r b.source).2,u,out,patched prepared,
        executed,Strings.effects executed,StringScripts.observed yes,rfl⟩
    next => cases done
  next => cases ok

def run (r : Realm) : Program → Option Realm
  | [] => some r
  | b :: bs => (step r b).bind (fun t => run t bs)

inductive Runs : Realm → Program → Realm → Prop where
  | nil : Runs r [] r
  | cons : Step r b t → Runs t bs final → Runs r (b :: bs) final

theorem runs (ok : run r bs = some final) : Runs r bs final := by
  induction bs generalizing r with
  | nil => cases ok;exact .nil
  | cons b bs ih =>
    obtain ⟨t,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (step_sound first) (ih rest)

def check (p : Program) := !p.isEmpty && (run initial p).isSome
def Verified (p : Program) :=
  StringSearch.library.Specified ∧ p.isEmpty = false ∧ ∃ final, Runs initial p final

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨StringSearch.specified,ok.1,?_⟩
  cases hit : run initial p with
  | none => rw [hit] at ok;cases ok.2
  | some final => exact ⟨final,runs hit⟩

end JsProof.Test262.StringRegExp
