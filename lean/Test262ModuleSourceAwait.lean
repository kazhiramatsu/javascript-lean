import Test262ModuleSourceExport
import Test262ModuleSourceRealmProof
import Test262DynamicSourceLoad

/-!
An awaited source-phase request in asyncTest. The host supplies one
inert source object. Neither the import nor either assertion mutates
the prototype chain. Await resumes on the promise queue even when the
response is ready before registration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceAwait
open Objects
open ModuleSourceRealm
open ModuleSourceBinding (reserved sourceRecord)
open GeneratorMeta (ascii)
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleAsync.Read (take)
open ModuleSourceRealm.Read (ending parent same prototype)

structure Program where
  specifier : Values.Text
  expected : Values.Text
  deriving Repr

namespace Read
def beginTest (ts : Tokens) : Option Tokens := do
  let ⟨.word "function",false⟩ :: t ← take [.word "asyncTest",.lp,.word "async"] ts | none
  take [.lp,.rp,.lc] t

def finish (ts : Tokens) : Option Unit := do
  let [] ← take [.rc,.rp,.semi] ts | none

def localName (ts : Tokens) : Option (String × Tokens) := do
  let ⟨.word x,_⟩ :: ⟨.eq,_⟩ :: t ← take [.word "const"] ts | none
  guard (Realm.available x)
  return (x,t)

def ancestor (x : String) (ts : Tokens) : Option (String × Tokens) := do
  let (p,t) ← localName ts
  let t ← take (parent ++ [.word x,.rp,.semi]) t
  return (p,t)

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← localName (← beginTest ts)
  let (name,t) ← DynamicDormant.literal "source" (← take [.word "await"] t)
  let ⟨.str ty,_⟩ :: t ← take (.semi :: same ++ [.word "typeof",.word x,.comma]) t | none
  let (p,t) ← ancestor x (← ending t)
  let t ← take [.word "assert",.dot,.word "notSameValue",.lp,.word p,.comma,.word "null"] t
  let (q,t) ← ancestor p (← ending t)
  guard (Modules.distinct [x,p,q])
  let t ← take (same ++ [.word q,.comma] ++ prototype) t
  finish (← ending t)
  return ⟨name,ty⟩

def decode (source : String) : Option Program := do parse (← Runtime.tokenize false source)

def Reads (strict : Bool) (s : String) (p : Program) : Prop :=
  (DynamicDormant.Request.source p.specifier).Grammar strict ∧
    ∃ ts, Runtime.Lex.Scanned true true (bytes s) ts ∧ Runtime.tokenize strict s = some ts ∧
      parse ts = some p

theorem decoded {s p} (h : decode s = some p) (strict : Bool) : Reads strict s p := by
  obtain ⟨ts,scan,read⟩ := Objects.Assign.bind_some_iff.mp h
  refine ⟨DynamicDormant.Request.permitted _ _,ts,Runtime.tokenize_sound scan,?_,read⟩
  cases strict
  · exact scan
  · exact (Runtime.tokenize_strict s).trans scan

end Read

inductive Action where
  | inspect
  | done
  deriving Repr, DecidableEq

abbrev Engine := Async.State Action

def response (id : ObjectId) := Async.Outcome.fulfilled (.object id)
def completed := Async.Outcome.fulfilled (.scalar .undef)

-- 0 belongs to the async body, 1 to import.source, 2 to the ignored
-- promise returned by the harness's then call.
def register (early : Bool) (id : ObjectId) : Option Engine := do
  let e : Engine := {}
  let e := e.alloc.alloc
  let e ← if early then e.settle 1 (response id) else pure e
  let e ← e.subscribe 1 .inspect
  let e ← e.alloc.subscribe 0 .done
  if early then return e else e.settle 1 (response id)

def observed (id : ObjectId) : Option (Values.Text × ObjectId × ObjectId) := do
  let some mid ← (realm.node id).map Object.prototype | none
  let some base ← (realm.node mid).map Object.prototype | none
  let (.normal (.object target),_) ←
    get call realm abstractCtor (GeneratorMeta.key "prototype") (.object abstractCtor) 1 | none
  guard (base == target)
  return (typeName id,mid,base)

def resume (e : Engine) : Option Engine := do
  let [(.inspect,.fulfilled (.object id))] := e.queue | none
  let (ty,_,_) ← observed id
  guard (ty == ascii "object")
  {e with queue := []}.settle 0 completed

def report (e : Engine) : Option Engine := do
  let [(.done,.fulfilled (.scalar .undef))] := e.queue | none
  {e with queue := []}.settle 2 completed

structure Success (early : Bool) (first middle last : Engine) : Prop where
  requested : register early moduleObject = some first
  pending : first.lookup 0 = some (.pending [.done])
  scheduled : first.queue = [(.inspect,response moduleObject)]
  returned : first.lookup 1 = some (.settled (response moduleObject))
  resumed : resume first = some middle
  notified : middle.queue = [(.done,completed)]
  finished : report middle = some last
  settled : last.lookup 0 = some (.settled completed)
  clean : last.queue = [] ∧ last.unhandled = [] ∧ last.fresh = 3

theorem scheduled (early : Bool) : ∃ first middle last, Success early first middle last := by
  let first := (register early moduleObject).getD {}
  let middle := (resume first).getD {}
  refine ⟨first,middle,(report middle).getD {},?_⟩
  cases early <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def check : List Modules.File → Bool
  | [root] =>
    match Read.decode root.source with
    | some p => decide (Modules.Parse.ascii p.specifier = some reserved) &&
      decide (p.expected = ascii "object")
    | none => false
  | _ => false

structure Received (s : String) (p : Program) : Prop where
  read : ∀ strict, Read.Reads strict s p
  request : Modules.Parse.ascii p.specifier = some reserved
  response : ∀ (σ : Type) (api : DynamicSource.Host σ) (state : σ),
    DynamicSource.continueImport api ⟨sourceRecord,some (.object moduleObject)⟩ state .source =
      some (.fulfill (.object moduleObject),state)
  assertions : observed moduleObject = some (p.expected,wasmProto,abstractProto)
  distinct : wasmProto ≠ abstractProto
  branded : ModuleSourceBinding.Branded (.object moduleObject)
  queue : ∀ early, ∃ first middle last, Success early first middle last

def Pass (files : List Modules.File) : Prop :=
  ∃ root p, files = [root] ∧ Received root.source p

theorem sound {files} (h : check files = true) : Pass files := by
  unfold check at h
  split at h
  next root =>
    split at h
    next p read =>
      simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
      exact ⟨root,p,rfl,Read.decoded read,h.1,fun _ api state =>
        DynamicSource.supplied_source api _ state _,by rw [h.2]; rfl,
        by decide,ModuleSourceBinding.instanceOf,scheduled⟩
    next => contradiction
  next => contradiction

end JsProof.Test262.ModuleSourceAwait
