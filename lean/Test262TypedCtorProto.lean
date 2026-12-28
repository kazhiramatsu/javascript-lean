import Test262TypedCtorProtoRun

/-!
Both helper families permit only the selected passthrough. The host
gate matches the number of other realms requested by the source.
All acceptable constructor rosters are checked in helper order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorProto
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Visits)
open KeyedTable.Read (take word text Reader Atom)
open Assignments (ascii)
open TypedCallback.Read (binding raises simple same finish)
open ConstructorRealm (protoKey Realm)
open TypedArrays.Construction (Argument Geometry Constructs)

def Program.atKind (p : Program) (e : Element) :=
  observe p.target e (p.arg.arg e) p.expected

def check (withRealm : Bool) (p : Program) : Bool :=
  (decide ((p.target == .remote) = withRealm) && p.arg.small) &&
   (p.family.elements true).all p.atKind

structure Visit (p : Program) (e : Element) : Prop where
  realm : RealmReady e
  input : p.arg.Prepared e
  reached : Observed p.target e (p.arg.arg e) p.expected

structure Passed (withRealm : Bool) (p : Program) : Prop where
  host : (p.target == .remote) = withRealm
  setup : p.target.Setup
  helper : ∀ (features : Features) half, features.direct = [.passthrough] ∧
    Visits (Visit p) (p.family.elements half)

theorem verified {b : Bool} {p : Program} : check b p = true ↔ Passed b p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Values.checked_all]
  constructor
  · rintro ⟨⟨profile,bounds⟩,ok⟩
    refine ⟨profile,p.target.setup,fun f half =>
      ⟨f.only_passthrough,TypedArrayFamily.visits_iff.mpr ?_⟩⟩
    intro e member
    have yes := ((p.family.admitted e half).mp member).1
    have args := Input.prepared e bounds
    exact ⟨ready e,args,(observed_iff args.2.1).mp (ok e
      ((p.family.admitted e true).mpr ⟨yes,.inl rfl⟩))⟩
  · intro ok
    have good := (ok.helper ⟨true,true,false⟩ true).2
    have hit := TypedArrayFamily.visits_iff.mp good
    have small : p.arg.small = true := by
      obtain ⟨_,_,visit⟩ := TypedArrayFamily.visits_nonempty good
      exact visit.input.1
    refine ⟨⟨ok.host,small⟩,?_⟩
    intro e member
    have run := hit e member
    exact (observed_iff run.input.2.1).mpr run.reached

def verify := check false

def PassWith (withRealm strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed withRealm p

def Pass := PassWith false

theorem both {withRealm : Bool} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : check withRealm p = true) (mode : Bool) :
    PassWith withRealm mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified.mp checked⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  both bind comment lex read checked mode
end JsProof.Test262.TypedCtorProto
