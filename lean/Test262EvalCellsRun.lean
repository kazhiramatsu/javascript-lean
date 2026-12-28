import Test262EvalCellsRead

/-!
The escaped closure contains a lexical path and a name, not a saved value. Its later lookup uses the current memory, after deletion. The assignment case resolves the owner before writing, then resolves the read independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalCells
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)
open AnnexEval (Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self allowed permit)
open Objects.Properties (Fields Applied)
open AsyncFromSync (booleanToken endObject)
open Objects.Compound
open EvalPreflight (Destination)

def reserveSecond : Change → Store → Option Store
  | .untouched,s => some s
  | .deletion,s => s.declare "postDeletion"
  | .overwrite _,s => s.declare "postAssignment"

def start (p : Program) : Option Store := do
  let s ← ({} : Store).declare "initial"
  let u ← reserveSecond p.body.change s
  let v ← if p.initiallyNull then u.publish "initial" (.primitive .null) else some u
  match p.prior with
  | none => pure v
  | some n => pure (v.reserve localId p.body.name (num n))

structure Closure where
  id : Nat
  chain : Scope
  name : String

def capture (s : Store) (chain : Scope) (name label : String) : Closure × Store :=
  let (id,h) := s.script.functions.ordinary label
  (⟨id,chain,name⟩,{s with script := {s.script with functions := h}})

def active : Scope := enter true inside

structure ReturnState where
  store : Store
  escaped : Option Closure := none

def Store.writeLocal (s : Store) (x : String) (v : V) : Option Store := do
  let owner ← WithEval.claim (context x) active localFrame s.heap
  guard (sameHeap owner s.heap)
  writeVar s .caller x v

def Store.deleteLocal (s : Store) (x : String) : Option Store := do
  let owner ← WithEval.claim (context x) active localFrame s.heap
  guard (sameHeap owner s.heap)
  let (true,m) ← remove ⟨localId,x⟩ s.memory | none
  pure {s with memory := m}

theorem deleted {s x t} (ok : Store.deleteLocal s x = some t) :
    Env.Resolves (context x) s.heap active (.normal (some localFrame),s.heap) ∧
    fetch ⟨localId,x⟩ t.memory = none ∧ t.script = s.script ∧
    ∀ k, k ≠ ⟨localId,x⟩ → fetch k t.memory = fetch k s.memory := by
  obtain ⟨h,owner,ok⟩ := unpack ok
  obtain ⟨_,same,ok⟩ := unpack ok
  rw [same_iff.mp (allowed same)] at owner
  obtain ⟨⟨b,m⟩,removed,ok⟩ := unpack ok
  obtain ⟨c,prior,removed⟩ := unpack removed
  cases bit : c.deletable <;> rw [bit] at removed <;> cases removed
  · cases ok
  · cases ok
    exact ⟨WithEval.claim_iff.mp owner,erased ..,rfl,fun _ ne => unaffected ne _⟩

def saveDeleted (s : Store) (x : String) : Option (V × ReturnState) := do
  let t ← s.deleteLocal x
  let (c,u) := capture t active x "postDeletion"
  let w ← u.publish "postDeletion" (.object c.id)
  pure (.object c.id,⟨w,some c⟩)

def saveAssigned (s : Store) (x : String) (n : Nat) : Option (V × ReturnState) := do
  let t ← s.writeLocal x (num n)
  let v ← readValue t active localFrame x
  let u ← t.publish "postAssignment" v
  pure (v,⟨u,none⟩)

def finish (b : Body) (v : V) (s : Store) :=
  match b.change with
  | .untouched => some (v,ReturnState.mk s none)
  | .deletion => saveDeleted s b.name
  | .overwrite n => saveAssigned s b.name n

theorem delete_capture {s x v t} (ok : saveDeleted s x = some (v,t)) :
    ∃ c, t.escaped = some c ∧ c.chain = active ∧ c.name = x ∧ v = .object c.id ∧
      fetch ⟨localId,x⟩ t.store.memory = none ∧
      ∀ k, k ≠ ⟨localId,x⟩ → fetch k t.store.memory = fetch k s.memory := by
  obtain ⟨u,removed,ok⟩ := unpack ok
  obtain ⟨w,wrote,ok⟩ := unpack ok
  obtain ⟨_,_,wrote⟩ := unpack wrote
  cases wrote
  cases ok
  exact ⟨_,rfl,rfl,rfl,rfl,(deleted removed).2.1,(deleted removed).2.2.2⟩

theorem frame_value {s chain i x v} (ok : readValue s chain (.frame i) x = some v) :
    (fetch ⟨i,x⟩ s.memory).map Cell.value = some v := by
  obtain ⟨h,_,got⟩ := read_iff_value.mp ok
  obtain ⟨w,load,done⟩ := unpack got
  cases done
  exact load

theorem assigned_value {s x n v t} (ok : saveAssigned s x n = some (v,t)) :
    v = num n ∧ t.escaped = none ∧
    ∃ flag, fetch ⟨localId,x⟩ t.store.memory = some ⟨v,flag⟩ := by
  obtain ⟨u,stored,ok⟩ := unpack ok
  obtain ⟨h,_,stored⟩ := unpack stored
  obtain ⟨_,_,stored⟩ := unpack stored
  obtain ⟨m,written,stored⟩ := unpack stored
  obtain ⟨c,old,written⟩ := unpack written
  cases written
  cases stored
  obtain ⟨w,loaded,ok⟩ := unpack ok
  obtain ⟨z,saved,ok⟩ := unpack ok
  obtain ⟨_,_,saved⟩ := unpack saved
  cases saved
  cases ok
  have read := frame_value loaded
  change (fetch ⟨localId,x⟩ (put ⟨localId,x⟩ {c with value := num n} s.memory)).map Cell.value =
    some v at read
  rw [updated] at read
  cases read
  exact ⟨rfl,rfl,_,updated ..⟩

end JsProof.Test262.EvalCells
