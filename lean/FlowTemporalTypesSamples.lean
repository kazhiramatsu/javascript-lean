import FlowTemporalTypesWalk

/-!
Create sample values left to right before allocating the input
array. Symbol() consumes exactly one fresh identifier. The literal
then stores the realized list, rather than independently chosen
values for subsequent iterations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTypesComposition
open Objects Objects.Temporal TemporalWorld TemporalTypes
open TemporalInvalid (Site Realm Ready)
open GeneratorMeta (V key ascii)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u v z : World S}
  {r : TemporalInvalid.Realm} {s : Site} {e : TypeErrorInfo} {strict present : Bool}
  {p : TemporalTypes.Program} {x : V} {i j : ObjectId} {a : Attempt}
  {form : Form} {out : Stage} {args : List V} {xs ys : Bag}

variable {items : List Sample} {vs : List V}

def fresh : Code S V :=
  .read fun w => .write {w with symbol := w.symbol + 1} (.done (.symbol w.symbol))

def samples : List Sample → Code S (List V)
  | [] => .done []
  | .basic d::xs => (samples xs).bind fun vs => .done (.primitive d::vs)
  | .fresh::xs => fresh.bind fun x => (samples xs).bind fun vs => .done (x::vs)

theorem samples_iff : Runs sys (samples items) w vs t ↔ Evaluate w items vs t := by
  induction items generalizing w vs with
  | nil =>
    constructor
    · intro ok; cases ok; exact .nil
    · intro ran; cases ran; exact .done
  | cons item items ih =>
    cases item with
    | basic d =>
      rw [samples,Runs.bind_iff]
      constructor
      · rintro ⟨_,_,body,done⟩; cases done
        exact .basic (ih.mp body)
      · intro ran
        cases ran with
        | basic tail => exact ⟨_,_,ih.mpr tail,.done⟩
    | fresh =>
      rw [samples,Runs.bind_iff]
      constructor
      · rintro ⟨_,_,first,tail⟩
        rw [fresh,Runs.read_iff,Runs.write_iff,Runs.done_iff] at first
        obtain ⟨rfl,rfl⟩ := first
        obtain ⟨_,_,body,done⟩ := Runs.bind_iff.mp tail
        cases done
        exact .fresh (ih.mp body)
      · intro ran
        cases ran with
        | fresh tail =>
          exact ⟨_,_,.read (.write .done),Runs.bind_iff.mpr ⟨_,_,ih.mpr tail,.done⟩⟩

def count : List Sample → Nat
  | [] => 0
  | .basic _::xs => count xs
  | .fresh::xs => count xs + 1

theorem symbols (eval : Evaluate w items vs t) :
    vs = realize w.symbol items ∧ w.extendsHeap t ∧ t.symbol = w.symbol + count items := by
  induction eval with
  | nil => exact ⟨rfl,World.unchanged _,rfl⟩
  | basic _ ih => exact ⟨congrArg (List.cons _) ih.1,ih.2⟩
  | fresh _ ih =>
    refine ⟨congrArg (List.cons _) ih.1,ih.2.1,?_⟩
    rw [count,← Nat.add_assoc,Nat.add_right_comm]
    exact ih.2.2

def array (r : TemporalInvalid.Realm) (vs : List V) : Code S ObjectId :=
  match Arrays.literal (some r.arrayProto) (vs.map some) with
  | none => .blocked "sample array exceeds maximum length"
  | some o => allocate o

theorem array_iff : Runs sys (array r vs) w i t ↔ Literal r w vs i t := by
  rw [array]
  constructor
  · intro ran
    split at ran
    next => cases ran
    next o ok =>
      obtain ⟨eq,state⟩ := allocate_iff.mp ran
      exact ⟨o,ok,eq.symm,state.symm⟩
  · rintro ⟨o,yes,rfl,rfl⟩
    rw [yes]
    exact allocate_iff.mpr ⟨rfl,rfl⟩

theorem array_keeps (made : Literal r w vs i t) : w.extendsHeap t := by
  obtain ⟨o,_,_,rfl⟩ := made
  exact (World.push_state w o none).2.2.2

theorem context (ok : Checked p) (live : Global r e p.site w) (clean : Clean r w)
    (evaluated : Evaluate w p.samples vs u) (array : Literal r u vs j v)
    (start : TemporalInvalid.Setup r v p.binding i z) :
    TemporalTypes.Context r e p.site z i := by
  obtain ⟨id,t,run,shared,pres⟩ := TemporalInvalid.setup r v ok.setup
  have eq := deterministic ((TemporalInvalidComposition.setup_iff (sys := system)).mpr run)
    (TemporalInvalidComposition.setup_iff.mpr start)
  obtain ⟨rfl,rfl⟩ := eq
  have kept := World.append (symbols evaluated).2.1 (World.append (array_keeps array) pres)
  refine ⟨live.preserved kept,clean.preserved kept,?_⟩
  intro proto
  have initialized := ok.mode
  rw [matchesReceiver,ite_eq_left proto] at initialized
  exact shared initialized

end JsProof.Test262.TemporalTypesComposition
