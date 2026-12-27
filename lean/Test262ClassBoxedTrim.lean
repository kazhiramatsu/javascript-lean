import Test262ClassBoxedConstruct

/-!
String.prototype.trim retrieves the inherited method before converting
its receiver. The intrinsic String toString method requires StringData.
Only string wrapper receivers are accepted. The conversion still tests
the well-known symbol before the ordinary path.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBoxed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open GeneratorMeta (Probe)

def Data (h : World) (id : ObjectId) (k : Key) (v : V) :=
  ObjectBox.read h id k = some v ∧
    Get plain.calls h id k (.object id) h.nodes.length (.normal v,h)

def textMethod (h : World) (fn self : V) (args : List V) : Option (Outcome State V) := do
  guard args.isEmpty
  guard (decide (fn = .object stringMethod))
  let .object i := self | none
  let .primitive (.text s) ← ObjectBox.wrapped h i | none
  return (.normal (.primitive (.text s)),h)

def conversion : Conversion.Operations State :=
  { Compound.conversion with
    callable := fun _ fn => decide (fn = .object stringMethod)
    call := textMethod }

def trim (h : World) (id : ObjectId) : Option V := do
  let method ← ObjectBox.read h id (key "trim")
  guard (decide (method = .object trimMethod))
  let exotic ← ObjectBox.read h id (.symbol 11)
  guard (decide (exotic = .undef))
  let ordinary ← ObjectBox.read h id Conversion.toStringKey
  guard (decide (ordinary = .object stringMethod))
  let .primitive (.text s) ← ObjectBox.wrapped h id | none
  return .primitive (.text (Strings.Trimming.strip .both s))

def Trimmed (h : World) (id : ObjectId) (v : V) :=
  Data h id (key "trim") (.object trimMethod) ∧ Data h id (.symbol 11) .undef ∧
    Data h id Conversion.toStringKey (.object stringMethod) ∧
    ∃ s result, ObjectBox.wrapped h id = some (.primitive (.text s)) ∧
      Conversion.Exotic.Converts conversion 11 h (some .string) (.object id)
        (.normal (.primitive (.text s)),h) ∧
      Strings.Trimming.Trims .both s result ∧ v = .primitive (.text result)

variable {h : World} {id : ObjectId} {k : Key} {v : V}

theorem data_iff : ObjectBox.read h id k = some v ↔ Data h id k v := by
  refine ⟨fun ok => ⟨ok,?_⟩,fun ok => ok.1⟩
  obtain ⟨hit,found,done⟩ := unpack ok
  cases hit with
  | none =>
    cases done
    exact ⟨_,search_iff.mpr found,.absent⟩
  | some r =>
    obtain ⟨_,d⟩ := r
    cases d <;> cases done
    exact ⟨_,search_iff.mpr found,.data⟩

theorem converted {s : Text}
    (absent : ObjectBox.read h id (.symbol 11) = some .undef)
    (method : ObjectBox.read h id Conversion.toStringKey = some (.object stringMethod))
    (wrapped : ObjectBox.wrapped h id = some (.primitive (.text s))) :
    Conversion.Exotic.Converts conversion 11 h (some .string) (.object id)
      (.normal (.primitive (.text s)),h) := by
  apply Conversion.Exotic.run_iff.mp
  unfold Conversion.Exotic.run Conversion.Exotic.fromObject
  dsimp only [conversion,Compound.conversion]
  rw [absent]
  change Conversion.ordinary conversion h id .string = _
  unfold Conversion.ordinary Conversion.attempt
  dsimp only [conversion,Compound.conversion,Conversion.Hint.first]
  rw [method]
  change Option.bind (Option.map _ (textMethod h (.object stringMethod) (.object id) [])) _ = _
  unfold textMethod
  dsimp only
  rw [wrapped]
  rfl

theorem trim_iff : trim h id = some v ↔ Trimmed h id v := by
  constructor
  · intro ok
    obtain ⟨_,method,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    rw [of_decide_eq_true (guarded same)] at method
    obtain ⟨_,exotic,ok⟩ := unpack ok
    obtain ⟨_,absent,ok⟩ := unpack ok
    rw [of_decide_eq_true (guarded absent)] at exotic
    obtain ⟨_,ordinary,ok⟩ := unpack ok
    obtain ⟨_,found,ok⟩ := unpack ok
    rw [of_decide_eq_true (guarded found)] at ordinary
    obtain ⟨value,wrapped,done⟩ := unpack ok
    cases value with
    | primitive d =>
      cases d <;> cases done
      exact ⟨data_iff.mp method,data_iff.mp exotic,data_iff.mp ordinary,_,_,wrapped,
        converted exotic ordinary wrapped,Strings.Trimming.strip_iff.mp rfl,rfl⟩
    | _ => cases done
  · rintro ⟨method,exotic,ordinary,_,_,wrapped,_,trims,rfl⟩
    rw [← Strings.Trimming.strip_iff.mpr trims]
    exact repack method.1 (repack (x := ()) (by rw [decide_eq_true rfl];rfl)
      (repack exotic.1 (repack (x := ()) (by rw [decide_eq_true rfl];rfl)
        (repack ordinary.1 (repack (x := ()) (by rw [decide_eq_true rfl];rfl)
          (repack wrapped rfl))))))
end JsProof.Test262.ClassBoxed
