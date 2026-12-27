import ObjectStringNormalizeLaws
import Test262StringMethodLoan
import Test262StringCallScripts
import Test262StringGuardRealm

/-! A fresh String.prototype.normalize reference is read before
evaluating the optional argument. Right-side expected values are read
only after receiver and form conversion and Unicode normalization. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringNormalize
open Objects
open Strings
open StringScripts (Argument World Eval evaluate arguments)
open StringCalls (origin ops)
open Values (Text)

def site : StringMethodLoan.Site := ⟨StringGuard.Method.normalize.property,23⟩

def initial : World :=
  let base := StringScripts.boxPrototype origin [(site.key,BoxedBrand.link site.id)]
  let start := StringScripts.initial.setNode origin base
  {start with nodes := start.nodes ++ [{}]}

theorem installed :
    StringGuard.Listed .normalize ∧
    StringMethodLoan.Resolved site initial (.object origin) initial :=
  ⟨StringGuard.listed _,StringMethodLoan.resolved rfl⟩

structure Assertion where
  receiver : Argument
  params : List Argument
  expected : Argument
  deriving Lean.ToExpr

def selected : List Objects.Value → Option (Option Objects.Value)
  | [] => some none
  | [v] => some (some v)
  | _ => none

def observed (h : World) (a : Assertion) : Option World := do
  let (r,t) ← evaluate a.receiver h
  let (.normal fn,u) ← site.lookup t r | none
  if fn = site.value then
    let (vs,mid) ← arguments a.params u
    let arg ← selected vs
    let (.ok out,last) ← Normalization.run 8 ops mid r arg | none
    let (.primitive (.text w),final) ← evaluate a.expected last | none
    if out = w then return final else none
  else none

def Observed (h : World) (a : Assertion) (final : World) :=
  ∃ r t u vs mid arg w last, evaluate a.receiver h = some (r,t) ∧
    StringMethodLoan.Resolved site t r u ∧ StringScripts.Arguments a.params u vs mid ∧
    selected vs = some arg ∧ Normalization.Normal ops mid r arg w last ∧
    evaluate a.expected last = some (.primitive (.text w),final)

theorem observes (hit : observed h a = some final) : Observed h a final := by
  obtain ⟨⟨r,t⟩,recv,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨read,look,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next fn u =>
    split at rest
    next eq =>
      subst fn
      obtain ⟨⟨vs,mid⟩,args,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨arg,chosen,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨answer,call,rest⟩ := Assign.bind_some_iff.mp rest
      split at rest
      next out last =>
        obtain ⟨value,want,done⟩ := Assign.bind_some_iff.mp rest
        split at done
        next w endHeap =>
          split at done
          next same =>
            subst w
            cases done
            exact ⟨r,t,u,vs,mid,arg,out,last,recv,StringMethodLoan.resolved look,
              StringScripts.arguments_iff.mp args,chosen,Normalization.sound call,want⟩
          next => cases done
        next => cases done
      next => cases rest
    next => cases rest
  next => cases rest

end JsProof.Test262.StringNormalize
