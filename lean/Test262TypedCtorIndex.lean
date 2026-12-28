import Test262TypedCtorIndexRun

/-!
Convert each immutable argument once, independently of the typed
array brand. Specialize the geometric proof to each admissible element
width and recover the full ordered forEach events on the original rows.
The trailing boolean conversion has its own alignment-sensitive branch.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorIndex
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open TypedArrays.Region (Fault Constructed)
open DataViews (Error)
open TypedCtorNew (Size)

open ArrayCallback.Dense
open TypedCtorBuffer (Body Claim Performed)
open TypedCtorBuffer (performed_iff)

def Fork.check (f : Fork) (e : Element) (b : Backing) : Body :=
  let q := if e.bytes = f.width then Claim.offset (.ofNat f.expected) else .rejects f.error
  .window b.storage false [⟨⟨.number (.ofNat 1),.missing⟩,q⟩]

def extra (e : Element) : Path → Option Fork → Bool
  | .offset b,some f => (f.check e b).verify false e
  | .count,none | .explicit _,none => true
  | _,_ => false

def Extra (e : Element) : Path → Option Fork → Prop
  | .offset b,some f => ArrayScripts.primitiveNumber (.flag true) = some (.ofNat 1) ∧
      Performed false e (f.check e b)
  | .count,none | .explicit _,none => True
  | _,_ => False

theorem extra_iff {e path branch} : extra e path branch = true ↔ Extra e path branch := by
  cases path <;> cases branch <;> first
    | exact ⟨(fun h => by cases h),False.elim⟩
    | exact ⟨fun _ => True.intro,fun _ => rfl⟩
    | exact ⟨fun ok => ⟨rfl,performed_iff.mp ok⟩,fun ok => performed_iff.mpr ok.2⟩

def rowFits (path : Path) (e : Element) (r : Row) := path.fits e r.expected

def checked (p : Program) (e : Element) (r : Row) :=
  r.valid p.hooks p.path && rowFits p.path e r

structure Row.Executed (p : Program) (e : Element) (i : Nat) (r : Row) : Prop where
  read : r.Fields p.rows i
  input : p.path.indices r.input = true
  converted : ∃ x, Numeric p.hooks r.input x ∧ DataViews.toIndex x = .ok r.expected ∧
    Output e x r.expected p.path

structure Executed (p : Program) (e : Element) : Prop where
  realm : TypedCtorProto.RealmReady e
  loop : Table.Done Row.literal p.rows {} {} noCall (checked p e)
  all : ∀ i r, Table.atRow p.rows i = some r → r.Executed p e i
  after : Extra e p.path p.branch

def verify (p : Program) :=
  ((decide (0 < p.rows.length ∧ p.rows.length ≤ 32) &&
    p.rows.all (Row.valid p.hooks p.path)) &&
    (p.family.elements true).all fun e =>
      p.rows.all (rowFits p.path e) && extra e p.path p.branch)

structure Passed (p : Program) : Prop where
  nonempty : 0 < p.rows.length
  helpers : ∀ (flags : Features) half, flags.direct = [.passthrough] ∧
    Visits (Executed p) (p.family.elements half)

theorem executed {e : Element} {p : Program} (small : p.rows.length ≤ 32)
    (ready : p.rows.all (Row.valid p.hooks p.path) = true)
    (fits : p.rows.all (rowFits p.path e) = true)
    (post : extra e p.path p.branch = true) : Executed p e := by
  have every : p.rows.all (checked p e) = true := by
    rw [Values.checked_all] at ready fits ⊢
    exact fun r mem => Bool.and_eq_true_iff.mpr ⟨ready r mem,fits r mem⟩
  refine ⟨TypedCtorProto.ready e,Table.visits _ _ _ _ (Nat.le_trans small (by decide)) every,
    ?_,extra_iff.mp post⟩
  intro i r hit
  obtain ⟨input,x,conversion,idx⟩ := valid_iff.mp (Table.from_all ready hit)
  exact ⟨fields hit,input,x,conversion,idx,observed idx (Table.from_all fits hit)⟩

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨nonempty,small⟩,ready⟩,all⟩ := ok
  rw [Values.checked_all] at all
  refine ⟨nonempty,fun f half => ⟨f.only_passthrough,TypedArrayFamily.visits_iff.mpr ?_⟩⟩
  intro e selected
  have seen := ((p.family.admitted e half).mp selected).1
  have good := all e ((p.family.admitted e true).mpr ⟨seen,.inl rfl⟩)
  obtain ⟨fit,extra⟩ := Bool.and_eq_true_iff.mp good
  exact executed small ready fit extra

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedCtorIndex
