import FlowClassLineageFrame

/-! The constructor body comes from Target. The receiver prototype
    comes from NewTarget. Check inherited name restrictions before
    allocating either the receiver or its arguments object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectLineage.LineageFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (Brand)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

def select (id fallback : ObjectId) : Code ObjectId :=
  (load id (key "prototype")).bind fun
    | .object proto => insist (proto != globalId) (.done proto)
    | _ => .done fallback

theorem select_effect (id fallback h) :
    Reads h (select id fallback) (prototypeFor h id fallback) := by
  have seen := loaded id (key "prototype") h
  unfold Reads at seen ⊢
  rw [select,sequence,seen,prototypeFor]
  cases read h id (key "prototype") with
  | none => rfl
  | some v =>
    cases v with
    | object proto =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      cases proto != globalId <;> rfl
    | _ => rfl

def receiver (proto : ObjectId) (params : List String) (items : List Init)
    (vs : List V) : Code Answer :=
  (make (Boxing.blank proto)).bind fun i =>
  (argumentObject vs).bind fun arguments =>
  (body ⟨i,params,vs,arguments⟩ items).bind fun _ => .done (.normal (.object i))

theorem receiver_effect (proto params items vs h) :
    effect (receiver proto params items vs) h =
      (do
        let (i,t) := h.allocate (Boxing.blank proto)
        let (values,u) := argumentsObject t vs
        let final ← runInits ⟨i,params,vs,values⟩ u items
        return (.normal (.object i),final)) := by
  rw [receiver,sequence,show effect (make (Boxing.blank proto)) h =
    some (h.allocate (Boxing.blank proto)) by rfl]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,argument_object]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,body_effect]
  cases runInits _ _ items <;> rfl

def custom (other : ObjectId) (params : List String) (items : List Init)
    (vs : List V) : Code Answer :=
  (select other Brand.ordinary.prototype).bind fun proto =>
  if items.any writesName then
    (Flow.PrototypeGraph.contains proto Brand.function.prototype).bind fun linked =>
    .read fun h =>
    insist (!callable h proto && !linked) (receiver proto params items vs)
  else receiver proto params items vs

theorem custom_effect (other params items vs h) :
    effect (custom other params items vs) h = ordinary h other params items vs := by
  have seen := select_effect other Brand.ordinary.prototype h
  unfold Reads at seen
  rw [custom,sequence,seen,ordinary]
  cases prototypeFor h other Brand.ordinary.prototype with
  | none => rfl
  | some proto =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    cases items.any writesName with
    | false => exact receiver_effect _ _ _ _ _
    | true =>
      rw [ite_eq_left rfl,sequence,Flow.PrototypeGraph.contains_effect]
      cases Lineage.contains h proto Brand.function.prototype with
      | none => rfl
      | some linked =>
        dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,effect]
        cases !callable h proto && !linked with
        | false => rfl
        | true => exact receiver_effect _ _ _ _ _

end JsProof.Test262.ObjectLineage.LineageFlow
