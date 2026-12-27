import Test262KeyedTableResolve

/-!
Only matching receivers enter this profile. Invalid weak keys still
reach the method and produce a real TypeError. Unmodeled failures or
unsupported methods have no transition. An abrupt result retains the
argument state, including any freshly created symbols or objects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedTable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Keyed (Method)

abbrev Reply := Objects.Completion V

def request (args : List V) : Method → Option Keyed.Request
  | .add => some (.store (ClassDefault.argument args) .undef)
  | .set => some (.store (ClassDefault.argument args) (ClassDefault.argument args.tail))
  | .get => some (.get (ClassDefault.argument args))
  | .has => some (.has (ClassDefault.argument args))
  | .delete => some (.remove (ClassDefault.argument args))
  | .size => if args.isEmpty then some .size else none
  | .clear => some .clear
  | _ => none

def invoke (s : State) (target : Target) (m : Method) (args : List V) :
    Option (Reply × State) := do
  let table ← s.table target.id
  guard (decide (table.kind = target.kind))
  let req ← request args m
  guard (decide (req.method target.kind = m))
  let r ← Keyed.run s.reg target.kind target.id table.entries req
  return (r.reply,s.save target.id target.kind r.table)

def Invoked (s : State) (target : Target) (m : Method) (args : List V)
    (reply : Reply) (z : State) :=
  ∃ entries req out, s.table target.id = some ⟨target.kind,entries⟩ ∧
    request args m = some req ∧ req.method target.kind = m ∧
    Keyed.Executes s.reg target.kind target.id entries req ⟨reply,out⟩ ∧
    z = s.save target.id target.kind out

def call (s : State) (id : ObjectId) (c : Call) : Option (Reply × State) := do
  let target ← select s id c
  let (args,t) ← collect value s c.args
  invoke t target c.method args

def Called (s : State) (id : ObjectId) (c : Call) (reply : Reply) (z : State) :=
  ∃ target args t, Selected s id c target ∧ Collected value s c.args args t ∧
    Invoked t target c.method args reply z

variable {s z : State} {target : Target} {m : Method} {args : List V} {id : ObjectId}
  {c : Call} {out : Reply}

theorem invoke_iff : invoke s target m args = some (out,z) ↔ Invoked s target m args out z := by
  constructor
  · intro ok
    obtain ⟨⟨b,xs⟩,table,ok⟩ := unpack ok
    obtain ⟨_,kind,ok⟩ := unpack ok
    obtain ⟨_,req,ok⟩ := unpack ok
    obtain ⟨_,method,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,ran,done⟩ := unpack ok
    cases done
    have same : b = target.kind := of_decide_eq_true (guarded kind)
    cases same.symm
    exact ⟨_,_,_,table,req,of_decide_eq_true (guarded method),Keyed.run_iff.mp ran,rfl⟩
  · rintro ⟨_,_,_,table,req,method,ran,rfl⟩
    exact repack table (repack (x := ()) (by dsimp only;rw [decide_eq_true rfl];rfl)
      (repack req (repack (x := ()) (by rw [decide_eq_true method];rfl)
        (repack (Keyed.run_iff.mpr ran) rfl))))

theorem call_iff : call s id c = some (out,z) ↔ Called s id c out z := by
  constructor
  · intro ok
    obtain ⟨_,sel,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,args,ok⟩ := unpack ok
    exact ⟨_,_,_,select_iff.mp sel,collected_iff.mp args,invoke_iff.mp ok⟩
  · rintro ⟨_,_,_,sel,args,ok⟩
    exact repack (select_iff.mpr sel) (repack (collected_iff.mpr args) (invoke_iff.mpr ok))

def slots (s : State) (id : ObjectId) : Option Brand := (s.table id).map Table.kind

theorem Invoked.enter (ok : Invoked s target m args out z)
    (next : ObjectId → Option (Outcome ObjectBox.State V)) :
    Keyed.enter (slots s) target.kind (.object target.id) s.heap next = next target.id := by
  obtain ⟨_,_,_,table,_⟩ := ok
  apply Keyed.accepted
  unfold slots
  rw [table];rfl

theorem Invoked.frame (ok : Invoked s target m args out z) :
    z.heap = s.heap ∧ z.symbols = s.symbols ∧
    ∀ i, target.id ≠ i → z.table i = s.table i := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := ok
  exact ⟨rfl,rfl,fun _ ne => other_saved _ _ _ _ _ ne⟩

theorem Invoked.invalid (ok : Invoked s target m args .typeError z) :
    (∃ k v, request args m = some (.store k v) ∧ Keyed.keyFor s.reg target.kind k = none) ∧
    ∀ i, z.table i = s.table i := by
  obtain ⟨_,_,_,table,req,_,ran,rfl⟩ := ok
  cases ran with
  | invalid bad =>
    refine ⟨⟨_,_,req,bad⟩,?_⟩
    intro i
    by_cases eq : target.id = i
    · cases eq
      exact (saved _ _ _ _).trans table.symm
    · exact other_saved _ _ _ _ _ eq

theorem Invoked.valid (ok : Invoked s target m args out z)
    (valid : ∀ xs, s.table target.id = some ⟨target.kind,xs⟩ → Keyed.Valid s.reg target.kind xs) :
    ∃ xs, z.table target.id = some ⟨target.kind,xs⟩ ∧ Keyed.Valid z.reg target.kind xs := by
  obtain ⟨_,_,_,table,_,_,ran,rfl⟩ := ok
  exact ⟨_,saved _ _ _ _,ran.preserves (valid _ table)⟩
end JsProof.Test262.KeyedTable
