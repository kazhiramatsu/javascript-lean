import Test262IteratorArgumentsFrame

/-!
The callback receives the helper's actual element and numeric index.
Methods operating on plain objects must see their own receiver.
The only borrowed methods are the five lazy Iterator prototype methods.
Their pristine Function.prototype.call dispatch is projected directly
onto the specified receiver and explicit argument.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorArguments
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)
open IteratorTrace (localValue setLocal bump dispatch)
open IteratorStream (Env)

open IteratorStream (completed complete_ok)

def callback (h : Memory) (x : V) : Callback → Option Response
  | .identity => some (.normal x,h)
  | .constant v => some (.normal (.primitive v),h)
  | .inner => do
    let .object id ← localValue h "inner" | none
    return (.normal (.object id),h)

def sent (h : Memory) (self : V) (args : List V) : Code → Option Response
  | .iterator owner => do
    guard (decide (self = .object owner ∧ args = []))
    return (.normal self,h)
  | .member owner a => do
    guard (decide (self = .object owner))
    perform h args a
  | .callback f => do
    guard (decide (self = .undef))
    let [v,.primitive (.number _)] := args | none
    callback h v f

def forward (s : State) (fn : ObjectId) (self : V) (args : List V) (h : Memory) : Response :=
  completed h ((s.methods.lookup fn).bind (sent h self args))

def hooks (s : State) : Hooks Cell := ⟨forward s,fun _ f => (s.methods.lookup f).isSome⟩

theorem invoked {s : State} {fn self args h owner a}
    (lookup : s.methods.lookup fn = some (.member owner a))
    (valid : (data (forward s fn self args h).2).invalid = false) :
    self = .object owner ∧ perform h args a = some (forward s fn self args h) := by
  have hit := complete_ok valid
  have resolved : ((s.methods.lookup fn).bind (sent h self args)) =
      some (forward s fn self args h) := hit
  rw [lookup] at resolved
  change sent h self args (.member owner a) = _ at resolved
  obtain ⟨_,yes,ok⟩ := unpack resolved
  exact ⟨of_decide_eq_true (guarded yes),ok⟩

theorem next_args {s : State} {fn self args h owner x}
    (lookup : s.methods.lookup fn = some (.member owner (.count 0 x)))
    (valid : (data (forward s fn self args h).2).invalid = false) :
    self = .object owner ∧ args = [] :=
  ⟨(invoked lookup valid).1,(next_checked (invoked lookup valid).2).1⟩

theorem return_args {s : State} {fn self args h owner x}
    (lookup : s.methods.lookup fn = some (.member owner (.close 0 x)))
    (valid : (data (forward s fn self args h).2).invalid = false) :
    self = .object owner ∧ args = [] :=
  ⟨(invoked lookup valid).1,(close_checked (invoked lookup valid).2).1⟩

def context (s : State) : Iteration.Guard.Context Cell :=
  ⟨hooks s,Symbols.Constant.toPrimitive.id,fun _ => none,fun h => (.undef,(stuck h).2)⟩

def argument (s : State) : Arg → Option (V × State)
  | .limit n => some (.primitive (.number n),s)
  | .reference x => do return (← localValue s.heap x,s)
  | .callback f =>
    let (id,s) := install s (.callback f)
    some (.object id,s)

def prepare (s : State) (p : Input) : Option (ObjectId × V × State) := do
  guard (decide (staticRead s.heap iterProto (key p.method.label) = some (.object p.method.id)))
  let .object i ← localValue s.heap p.name | none
  let (arg,t) ← argument s p.arg
  return (i,arg,t)

def launch (s : State) (p : Input) : Option State := do
  guard p.method.suspends
  let (i,arg,t) ← prepare s p
  let (.normal (k,r),h) ← Iteration.Guard.enter (context t) .fixed
    (IteratorTrace.required p.method) t.heap arg (.object i) | none
  let (.normal (.object id),result) ← IteratorTrace.start h r none p.method arg k | none
  guard (!(data result).invalid)
  return saveHeap t (setLocal result "it" true (.object id))

def Launched (s : State) (p : Input) (z : State) :=
  p.method.suspends = true ∧ ∃ i arg t k r h id result,
    prepare s p = some (i,arg,t) ∧
    Iteration.Guard.Entered (context t) .fixed (IteratorTrace.required p.method)
      t.heap arg (.object i) (.normal (k,r),h) ∧
    IteratorTrace.start h r none p.method arg k = some (.normal (.object id),result) ∧
    (data result).invalid = false ∧ z = saveHeap t (setLocal result "it" true (.object id))

theorem launch_iff {s p z} : launch s p = some z ↔ Launched s p z := by
  constructor
  · intro ok
    obtain ⟨_,lazyMethod,rest⟩ := unpack ok
    obtain ⟨⟨i,arg,t⟩,ready,rest⟩ := unpack rest
    obtain ⟨⟨exit,h⟩,hit,rest⟩ := unpack rest
    cases exit with
    | normal pair =>
      obtain ⟨k,r⟩ := pair
      obtain ⟨⟨exit,result⟩,ran,rest⟩ := unpack rest
      cases exit with
      | normal v =>
        cases v with
        | object id =>
          obtain ⟨_,valid,eq⟩ := unpack rest
          cases eq
          exact ⟨guarded lazyMethod,i,arg,t,k,r,h,id,result,ready,
            Iteration.Guard.enter_iff.mp hit,ran,IteratorTrace.false_of_guard valid,rfl⟩
        | _ => cases rest
      | _ => cases rest
    | _ => cases rest
  · rintro ⟨lazyMethod,i,arg,t,k,r,h,id,result,ready,hit,ran,valid,rfl⟩
    have one : (guard p.method.suspends : Option Unit) = some () := by rw [lazyMethod];rfl
    have two : (guard (!(data result).invalid) : Option Unit) = some () := by rw [valid];rfl
    exact repack one (repack ready (repack (Iteration.Guard.enter_iff.mpr hit)
      (repack ran (repack two rfl))))
end JsProof.Test262.IteratorArguments
