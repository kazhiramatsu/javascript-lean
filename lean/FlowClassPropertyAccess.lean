import FlowClassCall
import Test262ClassProperties

/-!
The class property relation quantifies over *every* possible external
call. A hostile callback witnesses that any accepted access avoids a
getter or setter call. This also accounts for absent reads and creation
by ordinary assignment, which the one-way checker may decline.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.PropertyFlow
open Values Objects WithProperties ClassFlow
open Flow (Plan Runs)


def hostile : Calls Memory := fun _ _ _ h => (.typeError,h)

variable {s t : Store} {i : ObjectId} {k : Key} {v x : Objects.Value} {fuel : Nat}

private theorem descriptor_read {d : Option Descriptor}
    (ok : readDescriptor hostile s (.object i) d = (.normal v,t)) :
    t = s ∧ ∀ f, readDescriptor f s (.object i) d = (.normal v,s) := by
  cases d with
  | none => cases ok; exact ⟨rfl,fun _ => rfl⟩
  | some d =>
    cases d with
    | data => cases ok; exact ⟨rfl,fun _ => rfl⟩
    | accessor get =>
      cases get with
      | none => cases ok; exact ⟨rfl,fun _ => rfl⟩
      | some => cases ok

theorem get_ordinary :
    Objects.get hostile s i k (.object i) fuel = some (.normal v,t) ↔
      t = s ∧ ∀ f, Get f s i k (.object i) fuel (.normal v,s) := by
  constructor
  · intro ok
    rw [Objects.get] at ok
    cases path : search s i k fuel with
    | none => rw [path] at ok; cases ok
    | some found =>
      rw [path,Option.map_some,Option.some.injEq] at ok
      obtain ⟨same,all⟩ := descriptor_read ok
      refine ⟨same,fun f => Objects.get_iff.mpr ?_⟩
      rw [Objects.get,path,Option.map_some,all f]
  · rintro ⟨rfl,all⟩; exact Objects.get_iff.mp (all hostile)

private theorem data_extra {b : Bool}
    (ok : writeData s k v (.object i) = some (.normal b,t)) : t.extra = s.extra := by
  rw [writeData] at ok
  cases node : s.node i with
  | none => rw [node] at ok; cases ok
  | some o =>
    rw [node] at ok
    dsimp only at ok
    cases eq : o.replacement k v <;> rw [eq] at ok <;> cases ok <;> rfl

private theorem descriptor_write {d : Option Descriptor}
    (ok : writeDescriptor hostile s k v (.object i) d = some (.normal true,t)) :
    t.extra = s.extra ∧
      ∀ f, writeDescriptor f s k v (.object i) d = some (.normal true,t) := by
  cases d with
  | none => exact ⟨data_extra ok,fun _ => ok⟩
  | some d =>
    cases d with
    | data _ w =>
      cases w with
      | false => cases ok
      | true => exact ⟨data_extra ok,fun _ => ok⟩
    | accessor _ setter =>
      cases setter <;> cases ok

theorem set_ordinary :
    Objects.set hostile s i k v (.object i) fuel = some (.normal true,t) ↔
      t.extra = s.extra ∧ ∀ f, Objects.Set f s i k v (.object i) fuel (.normal true,t) := by
  constructor
  · intro ok
    rw [Objects.set] at ok
    cases path : search s i k fuel with
    | none => rw [path] at ok; cases ok
    | some found =>
      rw [path] at ok
      obtain ⟨same,all⟩ := descriptor_write (d := found.map Found.descriptor)
        (s := s) (k := k) (i := i) (v := v) ok
      refine ⟨same,fun f => Objects.set_iff.mpr ?_⟩
      rw [Objects.set,path]
      exact all f
  · rintro ⟨_,all⟩; exact Objects.set_iff.mp (all hostile)

/-- Resolve the base before decoding the property key. -/
def atKey {α : Type} (r : Reference) (cont : ObjectId → Key → ProgramStep α) : ProgramStep α :=
  fetch r.target.id fun i => choose (nameKey r.name) (cont i)

theorem at_key {α : Type} {r : Reference} {cont : ObjectId → Key → ProgramStep α} {a : α} :
    Runs machine (atKey r cont) s a t ↔
      ∃ i k, r.target.id s = some i ∧ nameKey r.name = some k ∧
        Runs machine (cont i k) s a t := by
  rw [atKey,fetch,Runs.read_iff,choose_iff]
  constructor
  · rintro ⟨i,h,rest⟩
    obtain ⟨k,eq,run⟩ := choose_iff.mp rest
    exact ⟨_,_,h,eq,run⟩
  · rintro ⟨i,k,base,key,run⟩
    exact ⟨_,base,choose_iff.mpr ⟨_,key,run⟩⟩

def load (i : ObjectId) (k : Key) (depth : Store → Nat) : ProgramStep Objects.Value :=
  Flow.ObjectEffect.normal (Flow.ObjectEffect.lift fun h =>
    Objects.get hostile h i k (.object i) (depth h)) .done

theorem load_iff {depth : Store → Nat} :
    Runs machine (load i k depth) s v t ↔
      t = s ∧ ∀ f, Get f s i k (.object i) (depth s) (.normal v,s) := by
  rw [load,Flow.ObjectEffect.normal_iff,← get_ordinary]
  constructor
  · rintro ⟨a,u,run,last⟩
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp last
    exact Runs.action_iff.mp run
  · exact fun run => ⟨v,t,Runs.action_iff.mpr run,.done⟩

def read (r : Reference) : ProgramStep Objects.Value :=
  atKey r fun i k => load i k (fun s => s.nodes.length)

theorem read_iff {r : Reference} :
    Runs machine (read r) s v t ↔ t = s ∧ r.Reads s v := by
  rw [read,at_key]
  constructor
  · rintro ⟨i,k,base,key,run⟩
    obtain ⟨same,all⟩ := load_iff.mp run
    exact ⟨same,i,k,base,key,all⟩
  · rintro ⟨same,i,k,base,key,all⟩
    exact ⟨i,k,base,key,load_iff.mpr ⟨same,all⟩⟩

def rightValue : Right → ProgramStep Objects.Value
  | .literal v => .done (.primitive v)
  | .read r => read r

theorem right_iff {r : Right} :
    Runs machine (rightValue r) s v t ↔ t = s ∧ r.Yields s v := by
  cases r with
  | read => exact read_iff
  | literal =>
    rw [rightValue,Runs.done_iff,Right.Yields]
    exact ⟨fun ⟨eq,same⟩ => ⟨same.symm,eq⟩,fun ⟨same,eq⟩ => ⟨eq,same.symm⟩⟩

def same (r : Reference) (rhs : Right) : ProgramStep Unit :=
  (read r).bind fun a =>
  (rightValue rhs).bind fun b =>
  Flow.ObjectEffect.require (Properties.same a b)

theorem same_iff {r : Reference} {rhs : Right} :
    Runs machine (same r rhs) s () t ↔
      t = s ∧ ∃ v, r.Reads s v ∧ rhs.Yields s v := by
  rw [same,Runs.bind_iff]
  constructor
  · rintro ⟨a,u,first,rest⟩
    obtain ⟨rfl,readA⟩ := read_iff.mp first
    obtain ⟨b,z,second,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨rfl,readB⟩ := right_iff.mp second
    obtain ⟨eq,rfl⟩ := Flow.ObjectEffect.require_iff.mp last
    cases (Properties.same_iff a b).mp eq
    exact ⟨rfl,a,readA,readB⟩
  · rintro ⟨rfl,v,readA,readB⟩
    exact ⟨v,_,read_iff.mpr ⟨rfl,readA⟩,Runs.bind_iff.mpr
      ⟨v,_,right_iff.mpr ⟨rfl,readB⟩,
        Flow.ObjectEffect.require_iff.mpr ⟨(Properties.same_iff v v).mpr rfl,rfl⟩⟩⟩

end JsProof.Test262.Classes.PropertyFlow
