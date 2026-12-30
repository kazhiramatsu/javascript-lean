import Test262TemporalConstructorInfinitySpread

/-!
Prepare every argument before conversion. Each helper call installs two accessors and a fresh observer carrying the exact primitive and user-supplied label. Readiness of earlier observers survives all later allocations.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorInfinity
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live)
open TemporalLex (take word arrow string family Reader Tokens)
open TemporalInfinity (Sign mark)
open GeneratorMeta (ascii key V)
open NumberHook (Hook Log Base)
variable {S : Type} {w t u z : World S} {r : Realm} {sym : SymbolId} {f : Family}
variable {xs : List Arg} {x : Arg} {n : Nat} {es : Log} {p : Program} {row : Row}
variable {i j : ObjectId} {strict : Bool} {q : Hook} {s : Text} {sign : Sign}

variable {v : V} {vs : List V}

inductive Make (proto : ObjectId) (sym : SymbolId) (w : World S) :
    Arg → V → World S → Prop where
  | calendar : Make proto sym w .calendar isoValue w
  | plain {x : Scalar} : Make proto sym w (.plain x) (.primitive (.number x.number)) w
  | observer {x : Scalar} {label : Text} {hook : Hook} {t : World S} :
      NumberHook.Installed hook w t → hook.proto = proto → hook.symbol = sym →
      hook.label = label → hook.result = x.number → Make proto sym w (.observer x label)
        (.object hook.receiver) t

inductive Prepared (sym : SymbolId) (w : World S) : Arg → V → Prop where
  | calendar : Prepared sym w .calendar isoValue
  | plain {x : Scalar} : Prepared sym w (.plain x) (.primitive (.number x.number))
  | observer {x : Scalar} {label : Text} {hook : Hook} :
      NumberHook.Ready hook w → hook.symbol = sym → hook.label = label → hook.result = x.number →
      Prepared sym w (.observer x label) (.object hook.receiver)

inductive MakeAll (proto : ObjectId) (sym : SymbolId) :
    World S → List Arg → List V → World S → Prop where
  | done {h : World S} : MakeAll proto sym h [] [] h
  | next {h u t : World S} {a : Arg} {v : V} {as : List Arg} {vs : List V} :
      Make proto sym h a v u → MakeAll proto sym u as vs t →
      MakeAll proto sym h (a::as) (v::vs) t

inductive Usable (sym : SymbolId) (w : World S) : List Arg → List V → Prop where
  | done : Usable sym w [] []
  | next {a : Arg} {v : V} {as : List Arg} {vs : List V} :
      Prepared sym w a v → Usable sym w as vs → Usable sym w (a::as) (v::vs)

theorem Prepared.keep (h : Prepared sym w x v) (e : w.extendsHeap t) : Prepared sym t x v := by
  cases h with
  | calendar => exact .calendar
  | plain => exact .plain
  | observer ready eq name result => exact .observer (ready.preserved e) eq name result

theorem Usable.keep (h : Usable sym w xs vs) (e : w.extendsHeap t) : Usable sym t xs vs := by
  induction h with
  | done => exact .done
  | next ready _ ih => exact .next (ready.keep e) ih

theorem make (base : Base w i sym) (a : Arg) :
    ∃ v t, Make i sym w a v t ∧ Prepared sym t a v ∧ w.extendsHeap t := by
  cases a with
  | calendar => exact ⟨_,_,.calendar,.calendar,World.unchanged _⟩
  | plain => exact ⟨_,_,.plain,.plain,World.unchanged _⟩
  | observer x label =>
    have h := NumberHook.installed base label x.number
    exact ⟨_,_,.observer h rfl rfl rfl rfl,.observer h.read rfl rfl rfl,h.kept⟩

theorem makeAll (base : Base w i sym) (args : List Arg) :
    ∃ vs t, MakeAll i sym w args vs t ∧ Usable sym t args vs ∧ w.extendsHeap t := by
  induction args generalizing w with
  | nil => exact ⟨[],_,.done,.done,World.unchanged _⟩
  | cons a as ih =>
    obtain ⟨v,u,one,ready,wu⟩ := make base a
    obtain ⟨vs,t,rest,tail,ut⟩ := ih (base.preserved wu)
    exact ⟨v::vs,t,.next one rest,.next (ready.keep ut) tail,World.append wu ut⟩

end JsProof.Test262.TemporalConstructorInfinity
