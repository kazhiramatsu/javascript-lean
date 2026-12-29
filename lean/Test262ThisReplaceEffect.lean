import Test262ThisReplaceWrite

/-!
Every single successful hit follows the ES2025 Symbol.replace lookup in the shared realm. The offset is exact and the invocation receives the search string, UTF-16 offset and original subject in order. The replacement is the primitive returned from the heap after assigning x.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisReplace
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (V)
open Objects (Object ObjectId Descriptor Heap)
open JsProof.Objects.Strings
open StringScripts (State World getter)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open ThisForward (Reader)

structure Input where
  subject : Text
  search : Text
  replacement : Text
  deriving Lean.ToExpr

def Input.job (a : Input) : Functional.Job := ⟨.object fn,a.subject,a.search⟩

def Input.ops (a : Input) (strict : Bool) := StringCallback.ops fn (callback strict a.replacement)

def Input.apply (a : Input) (strict : Bool) :=
  StringCallback.run fn (callback strict a.replacement) .once a.subject a.search initial

def Input.Evaluated (a : Input) (strict : Bool) :=
  StringCallback.Evaluated fn (callback strict a.replacement) .once a.subject a.search initial

def Input.entered (a : Input) (mode : Bool) (h : World) (i : Nat) (t : World) :=
  (a.ops mode).strings.conversion.call h (.object fn) .undef
    [text a.search,num i,text a.subject] = some (.normal (text a.replacement),t)

theorem effect {a : Input} (small : allowed a.replacement = true)
    (step : Functional.Applied (a.ops strict).strings a.job h i (.normal s,t)) :
    a.entered strict h i t ∧ s = a.replacement ∧ Changed h strict t := by
  obtain ⟨v,u,called,converted⟩ := Functional.normal step
  change (StringCallback.ops fn (callback strict a.replacement)).strings.conversion.call
    h (.object fn) .undef (a.job.args i) = _ at called
  have invoke := called
  rw [StringCallback.invoke] at called
  obtain ⟨eq,changed⟩ := callback_effect called
  subst v
  have same := (MatchCreation.primitive small (a.ops strict).strings u).symm.trans
    (coerce_iff.mpr converted)
  cases same
  exact ⟨invoke,rfl,changed⟩

structure Witness (a : Input) (mode : Bool) (out : Functional.Trace State) (i : Nat)
    (h : World) : Prop where
  lookup : Protocol.Executed .es2025 (a.ops mode)
    (StringCallback.request fn .once a.subject a.search).input initial (.normal none,h)
  first : Replacement.First a.subject a.search 0 i
  exactOffset : i ≤ 2^53
  entered : a.entered mode h i out.heap
  updated : Changed h mode out.heap

theorem performed {a : Input} (small : allowed a.replacement = true)
    (ok : a.Evaluated mode out) (normal : out.result = .normal value)
    (one : out.attempted = [i]) :
    ∃ h, Witness a mode out i h := by
  obtain ⟨h,lookup,ran⟩ := ok.stages
  obtain ⟨sites,past,_⟩ := ran.complete normal
  rw [one] at sites past
  have limit := Functional.offset (j := a.job) ran.subject sites (List.Mem.head _)
  cases sites with
  | one first =>
    cases past with
    | step applied rest =>
      cases rest
      obtain ⟨called,_,updated⟩ := effect (a := a) small applied
      exact ⟨h,lookup,first,limit,called,updated⟩

theorem Witness.unique {a : Input}
    (left : Witness a mode out i h) (right : Witness a mode out j t) :
    i = j ∧ h = t := by
  have eq := (Replacement.first_iff.mpr left.first).symm.trans
    (Replacement.first_iff.mpr right.first)
  have heap := (Protocol.run_iff.mpr left.lookup).symm.trans
    (Protocol.run_iff.mpr right.lookup)
  exact ⟨Option.some.inj eq,(Prod.mk.inj (Option.some.inj heap)).2⟩


def Input.assembled (a : Input) (i : Nat) :=
  a.job.add [] 0 i a.replacement ++ a.subject.drop (i + a.search.length)

theorem assembled {a : Input} (small : allowed a.replacement = true)
    (ok : a.Evaluated mode out) (normal : out.result = .normal value)
    (one : out.attempted = [i]) : value = a.assembled i := by
  obtain ⟨_,_,ran⟩ := ok.stages
  obtain ⟨_,_,built⟩ := ran.effects
  have singleton := (built.normal normal).1.symm.trans one
  rw [singleton] at built
  cases built with
  | invalid | thrown => cases normal
  | step called _ tail =>
    obtain ⟨_,eq,_⟩ := effect (a := a) small called
    cases tail
    cases normal
    rw [eq]
    rfl

end JsProof.Test262.ThisReplace
