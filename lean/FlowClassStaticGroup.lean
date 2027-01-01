import FlowClassStaticRead
import FlowClassEnumeration

/-! Key snapshots use ordinary own-key order and never invoke getters.
    Both the actual and expected arrays remain in the final world.
    A group carries the class's function table to the later observation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassStatic.StaticFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test isolate isolate_eq Cell)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Objects.Properties (Fields)
open Flow.Linear.Commands (receipt)
open SuperMethod.MethodFlow renaming Code → Instruction

def compare (id : ObjectId) (xs : List Values.Text) : Instruction Unit :=
  .read fun h => fetch (h.node id) fun o =>
  (Flow.Enumeration.create factory (names o)).bind fun _ =>
  (Flow.Enumeration.create factory (literals xs)).bind fun _ =>
  insist (decide (names o = literals xs)) (.done ())

theorem compare_effect (id xs h) :
    effect (compare id xs) h = (ClassStatic.compare h id xs).map receipt := by
  rw [compare,effect,ClassStatic.compare]
  cases h.node id with
  | none => rfl
  | some o =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,Flow.Enumeration.create_effect]
    cases Enumerate.create factory h (names o) with
    | none => rfl
    | some r =>
      rcases r with ⟨_,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,Flow.Enumeration.create_effect]
      cases Enumerate.create factory t (literals xs) with
      | none => rfl
      | some result =>
        rcases result with ⟨_,w⟩
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases decide (names o = literals xs) <;> rfl

def observe (s : StateAfter) (id : ObjectId) : Observation → Instruction Unit
  | .order xs => compare id xs
  | .read field expected => read s id field expected
  | .typeof field result => typeOf s id field result

theorem observe_effect (s id q) :
    effect (observe s id q) s.heap = (ClassStatic.observe s id q).map receipt := by
  cases q with
  | order xs => exact compare_effect id xs _
  | read field expected => exact read_effect s id field expected
  | typeof field result => exact type_effect s id field result

def group (g : Group) : Instruction Unit :=
  .read fun h =>
  .write (register h g.before) <|
  (blank g.className).bind fun cls =>
  .read fun t =>
  (isolate {heap := t} (install cls.ctor g.elements)).bind fun made =>
  .write (put made.2.heap g.className (.object cls.ctor)) <|
  .read fun u => .write (register u g.after) <|
  .read fun z => observe {made.2 with heap := z} cls.ctor g.query

theorem group_effect (g h) :
    effect (group g) h = (g.run h).map receipt := by
  rw [group,effect,effect,sequence,blank_effect,Group.run]
  cases ClassStatic.blank (register h g.before) g.className with
  | none => rfl
  | some pair =>
    rcases pair with ⟨cls,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
    rw [sequence,isolate_eq,install_effect]
    cases ClassStatic.install cls.ctor {heap := t} g.elements with
    | none => rfl
    | some w =>
      let z := register (put w.heap g.className (.object cls.ctor)) g.after
      exact observe_effect {w with heap := z} cls.ctor g.query

def groups := Flow.Series.compile group

theorem groups_effect (gs h) :
    effect (groups gs) h = (ClassStatic.groups h gs).map receipt :=
  Flow.Linear.Commands.series (run := fun h g => g.run h)
    (walk := ClassStatic.groups) group_effect (fun _ => rfl) (fun _ _ _ => rfl) h gs

theorem groups_append {xs ys h t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (groups (xs ++ ys)) h)
      (Flow.VM.start (.done ()) t) ↔
      ∃ u, Groups h xs u ∧ Groups u ys t := by
  rw [groups,Flow.Series.trace_append]
  constructor
  · rintro ⟨u,a,b⟩
    exact ⟨u,groups_iff.mp ((Flow.Linear.Commands.trace (groups_effect xs h)).mp a),
      groups_iff.mp ((Flow.Linear.Commands.trace (groups_effect ys u)).mp b)⟩
  · rintro ⟨u,a,b⟩
    exact ⟨u,(Flow.Linear.Commands.trace (groups_effect xs h)).mpr (groups_iff.mpr a),
      (Flow.Linear.Commands.trace (groups_effect ys u)).mpr (groups_iff.mpr b)⟩

end JsProof.Test262.ClassStatic.StaticFlow
