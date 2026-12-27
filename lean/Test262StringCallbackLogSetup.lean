import Test262StringCallbackLogFrame

/-! Both boxed strings are constructed before method invocation. The
original pattern participates in the protocol lookup. ToString unboxes
the receiver and then the pattern in the resulting heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCallbackLog
open Objects
open Values (Text)
open StringScripts (World State proto)
open Strings.Replacement (Mode)

def initial : World :=
  let h := StringScripts.initial
  {h with nodes := h.nodes ++ [proto 0,Arrays.build (some 1) 0 [],{}]}

theorem pristine : initial.node global = some (proto 0) ∧
    initial.node log = Arrays.literal (some 1) [] ∧
    initial.node function = some {} ∧ count initial = 0 := ⟨rfl,rfl,rfl,rfl⟩

structure Task where
  mode : Mode
  subject : Text
  search : Text
  replacement : Text
  deriving Repr, Lean.ToExpr

def wrapper (h : World) (s : Text) : Option (ObjectId × World) := do
  if StringEdition.supported (.text s) then
    let box ← Boxing.run StringEdition.boxing h .construct (.primitive (.text s))
    let .normal i := box.result | none
    return (i,box.heap)
  else none

def Wrapped (h : World) (s : Text) (i : ObjectId) (t : World) :=
  Boxing.Boxable (.primitive (.text s)) ∧
  ∃ box, Boxing.Executes StringEdition.boxing h .construct (.primitive (.text s)) box ∧
    box.result = .normal i ∧ t = box.heap

theorem wrapped (ok : wrapper h s = some (i,t)) : Wrapped h s i t := by
  rw [wrapper] at ok
  split at ok
  next valid =>
    obtain ⟨box,built,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next id norm =>
      cases rest
      exact ⟨StringEdition.boxable valid,box,Boxing.run_iff.mp built,norm,rfl⟩
    next => cases rest
  next => cases ok

structure Ready where
  subject : ObjectId
  query : ObjectId
  realm : World
  heap : World

def request (m : Mode) (s q : ObjectId) : Strings.Replacement.Request :=
  ⟨m,.object s,.object q,.object function⟩

def prepare (strict : Bool) (p : Task) : Option Ready := do
  let lib := library strict p.replacement
  let (q,t) ← wrapper initial p.search
  let (s,h) ← wrapper t p.subject
  let (.normal none,before) ← Strings.Protocol.run .es2025 lib (request p.mode s q).input h | none
  let (.normal a,u) ← Strings.toText lib.strings before (.object s) | none
  let (.normal b,v) ← Strings.toText lib.strings u (.object q) | none
  if a = p.subject ∧ b = p.search ∧ count v = 0 ∧ Strings.allowed p.replacement = true then
    return ⟨s,q,h,v⟩
  else none

structure Prepared (strict : Bool) (p : Task) (x : Ready) : Prop where
  listed : StringReplace.Listed p.mode
  wrappers : ∃ t, Wrapped initial p.search x.query t ∧ Wrapped t p.subject x.subject x.realm
  stages : ∃ before u,
    Strings.Protocol.Executed .es2025 (library strict p.replacement)
      (request p.mode x.subject x.query).input x.realm (.normal none,before) ∧
    Strings.Coerced (library strict p.replacement).strings before (.object x.subject)
      .string StringScripts.codec.asText (.normal p.subject,u) ∧
    Strings.Coerced (library strict p.replacement).strings u (.object x.query)
      .string StringScripts.codec.asText (.normal p.search,x.heap)
  empty : count x.heap = 0
  valid : Strings.allowed p.replacement = true

theorem prepared (ok : prepare strict p = some x) : Prepared strict p x := by
  obtain ⟨⟨q,t⟩,query,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨s,h⟩,subject,rest⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next before =>
    obtain ⟨_,left,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next a u =>
      obtain ⟨_,right,tail⟩ := Assign.bind_some_iff.mp rest
      split at tail
      next b v =>
        split at tail
        next valid =>
          cases tail
          obtain ⟨rfl,rfl,empty,good⟩ := valid
          exact ⟨StringReplace.listed _,⟨t,wrapped query,wrapped subject⟩,
            ⟨before,u,Strings.Protocol.run_iff.mp ran,Strings.coerce_iff.mp left,
              Strings.coerce_iff.mp right⟩,empty,good⟩
        next => cases tail
      next => cases tail
    next => cases rest
  next => cases rest

theorem dispatched (start : Prepared strict p x)
    (exec : Strings.Functional.Executed (library strict p.replacement).strings p.mode
      (job p.subject p.search) x.heap out) :
    Strings.Replacement.Dispatched .es2025 (library strict p.replacement)
      (request p.mode x.subject x.query) x.realm out := by
  obtain ⟨before,u,ran,left,right⟩ := start.stages
  refine ⟨before,ran,.value left (.value right ?_)⟩
  change Strings.Replacement.Selected _ p.mode (.object function) p.subject p.search x.heap out
  rw [Strings.Replacement.Selected,library,ite_eq_left (StringCallback.callable _ _ _)]
  exact exec

end JsProof.Test262.StringCallbackLog
