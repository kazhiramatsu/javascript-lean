import Test262IteratorFromRealm

/-!
Receiver lookup and calls thread the same heap. A wrapper stores
the record of the original receiver. The callback for its captured
next method can be a fresh closure made by a getter. An abrupt
completion carrying an unimplemented hook is never inspected as JS.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFrom
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open IteratorShape (ordinary fromId functionProto)
open Iteration (Record)
open Iteration.Helper (Request)
open Iteration.From (Handle)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source)

open ArrayCallback (argumentRecord argument_length indexValue)

def report (h : Memory) (args : List V) (name : String) (out : ObjectResult) : Option Response := do
  let .data n .. ← (argumentRecord root args).own Assign.lengthKey | none
  let t := setLocal h name true n
  return IteratorTrace.allocate t (result out)

theorem reported {h args name out ans} (ok : report h args name out = some ans) :
    ans = IteratorTrace.allocate (setLocal h name true (indexValue args.length)) (result out) := by
  rw [report,argument_length] at ok
  cases ok
  rfl

def userCall (h : Memory) (args : List V) : User → Option Response
  | .generate code => IteratorAccess.acquire h (.generated code)
  | .failed => some (IteratorTrace.raise h "Test262Error")
  | .forward n => IteratorStream.access ordinary h n nextKey
  | .answer v => some (.normal v,h)
  | .simple out => some (IteratorTrace.allocate h (result out))
  | .report name out => report h args name out
  | .getter i label v => do
    let t ← Iteration.Append.push h i [.primitive (.text label)]
    return (.normal (.primitive v),t)

def call (env : Env) : Calls Cell :=
  fun id self args h =>
    match env.users.lookup id with
    | some code => completed h (userCall h args code)
    | none =>
      if id = stringFn then completed h (beginText h self)
      else if id = textNext then completed h (advanceText h self)
      else if IteratorStream.callable ordinary h id then
        IteratorStream.call ordinary id self args h
      else match env.source with
        | some code => completed h (IteratorAccess.advance h id (.generated code))
        | none => stuck h

def callable (env : Env) (h : Memory) (id : ObjectId) :=
  (env.users.lookup id).isSome || id == stringFn || id == textNext ||
    IteratorStream.callable ordinary h id || ((data h).methods.lookup id).isSome

def hooks (env : Env) : Hooks Cell := ⟨call env,callable env⟩

theorem dispatched {env : Env} {id self args h code}
    (hit : env.users.lookup id = some code)
    (good : (data (call env id self args h).2).invalid = false) :
    userCall h args code = some (call env id self args h) := by
  have eq : call env id self args h = completed h (userCall h args code) := by
    unfold call
    rw [hit]
  rw [eq] at good ⊢
  exact complete_ok good

def convert (env : Env) (holder : ObjectId) (h : Memory) (v : V) :
    Option (Outcome Cell Handle) := do
  guard (decide (staticRead h holder (key "from") = some (.object fromId)))
  guard (decide (staticRead h iterCtor (key "prototype") = some (.object iterProto)))
  let out ← Iteration.From.run (hooks env) cfg h v
  guard (!(data out.2).invalid)
  return out

theorem converted {env holder h v out} (ok : convert env holder h v = some out) :
    Get (call env) h holder (key "from") (.object holder) h.nodes.length
      (.normal (.object fromId),h) ∧
    Get (call env) h iterCtor (key "prototype") (.object iterCtor) h.nodes.length
      (.normal (.object iterProto),h) ∧ Iteration.From.Returned (hooks env) cfg h v out ∧
    (data out.2).invalid = false := by
  obtain ⟨_,one,rest⟩ := unpack ok
  obtain ⟨_,two,rest⟩ := unpack rest
  obtain ⟨ans,ran,rest⟩ := unpack rest
  obtain ⟨_,valid,eq⟩ := unpack rest
  cases eq
  exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded one)) _,
    IteratorPlan.static_get (of_decide_eq_true (guarded two)) _,Iteration.From.run_iff.mp ran,
    IteratorTrace.false_of_guard valid⟩

def make (env : Env) (h : Memory) (v : V) : Option (Handle × Memory) := do
  let (.normal w,t) ← convert env iterCtor h v | none
  return (w,t)

theorem made {env h v w t} (ok : make env h v = some (w,t)) :
    ∃ r z, Iteration.From.Obtained (hooks env) cfg h v (.normal r,z) ∧
      Iteration.From.Exposed cfg z r (.normal w,t) := by
  obtain ⟨⟨exit,u⟩,got,rest⟩ := unpack ok
  cases exit with
  | normal handle =>
    cases rest
    obtain ⟨⟨status,j⟩,opened,exposed⟩ := (converted got).2.2.1
    cases status with
    | normal record => exact ⟨_,_,opened,exposed⟩
    | _ => cases exposed
  | _ => cases rest

def slot (w : Handle) (self : V) : Option Record :=
  if self = .object w.id then w.slot else none

def method (env : Env) (w : Handle) (self : V) (q : Request) (_args : List V)
    (h : Memory) : Option Response :=
  Iteration.From.apply (hooks env) root h (slot w self) q

theorem no_forward (env : Env) (w : Handle) (self : V) (q : Request) (args : List V) (h : Memory) :
    method env w self q args h = method env w self q [] h := rfl

theorem bad_receiver (env : Env) (w : Handle) (self : V) (q : Request)
    (args : List V) (h : Memory) (other : self ≠ .object w.id) :
    method env w self q args h = some (.typeError,h) := by
  rw [method,slot,ite_eq_right other];rfl

def request (env : Env) (w : Handle) (h : Memory) (q : Request) (args : List Datum) :
    Option (V × Memory) := do
  guard (decide (staticRead h w.id (property q) = some (.object (fn q))))
  let (.normal v,t) ← method env w (.object w.id) q (args.map Value.primitive) h | none
  guard (!(data t).invalid)
  return (v,t)

theorem requested {env w h q args v t} (ok : request env w h q args = some (v,t)) :
    Get (call env) h w.id (property q) (.object w.id) h.nodes.length
      (.normal (.object (fn q)),h) ∧
    Iteration.From.Applied (hooks env) root h w.slot q (.normal v,t) := by
  obtain ⟨_,got,rest⟩ := unpack ok
  obtain ⟨⟨status,u⟩,ran,rest⟩ := unpack rest
  cases status with
  | normal val =>
    obtain ⟨_,_,eq⟩ := unpack rest
    cases eq
    rw [method,slot,ite_eq_left rfl] at ran
    exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded got)) _,
      Iteration.From.apply_iff.mp ran⟩
  | _ => cases rest
end JsProof.Test262.IteratorFrom
