import ObjectIteratorZipRow

/-!
Joint iteration §§1–2. Require an object input before reading options.
GetOptionsObject(undefined) is a fresh null-prototype object with no
observable reads. Mode and padding use exact type tests without coercion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

structure Config where
  source : ObjectId
  mode : Mode
  padding : Option ObjectId := none

def modeKey := Key.string [109,111,100,101]
def paddingKey := Key.string [112,97,100,100,105,110,103]

def modeOf : Value → Option Mode
  | .primitive .undef => some .shortest
  | .primitive (.text s) =>
    if s = [115,104,111,114,116,101,115,116] then some .shortest
    else if s = [108,111,110,103,101,115,116] then some .longest
    else if s = [115,116,114,105,99,116] then some .strict
    else none
  | _ => none

def padding (source : ObjectId) (h : Heap S) : Value → Outcome S Config
  | .primitive .undef => (.normal ⟨source,.longest,none⟩,h)
  | .object p => (.normal ⟨source,.longest,some p⟩,h)
  | _ => (.typeError,h)

def property (ops : Hooks S) (h : Heap S) (i : ObjectId) (k : Key) : Option (Outcome S Value) :=
  get ops.call h i k (.object i) h.nodes.length

def select (ops : Hooks S) (source options : ObjectId) (v : Value) (h : Heap S) :
    Option (Outcome S Config) :=
  match modeOf v with
  | none => some (.typeError,h)
  | some .longest => do
    let p ← property ops h options paddingKey
    p.bind fun pad t => some (padding source t pad)
  | some mode => some (.normal ⟨source,mode,none⟩,h)

def configure (ops : Hooks S) (h : Heap S) : Value → Value → Option (Outcome S Config)
  | .object source,.primitive .undef => some (.normal ⟨source,.shortest,none⟩,h)
  | .object source,.object opt => do
    let m ← property ops h opt modeKey
    m.bind (select ops source opt)
  | _,_ => some (.typeError,h)

theorem reject_first {source : Value} (ops : Hooks S) (h : Heap S) (opts : Value)
    (invalid : ∀ i, source ≠ .object i) :
    configure ops h source opts = some (.typeError,h) := by
  cases source with
  | primitive | symbol => cases opts <;> rfl
  | object i => exact False.elim (invalid i rfl)

variable {ops : Hooks S} {h t u : Heap S} {src opts : ObjectId} {v p : Value}

theorem read_mode (read : Get ops.call h opts modeKey (.object opts) h.nodes.length (.normal v,t)) :
    configure ops h (.object src) (.object opts) = select ops src opts v t := by
  rw [configure,property,get_iff.mp read]
  rfl

theorem invalid_mode (read : Get ops.call h opts modeKey (.object opts) h.nodes.length (.normal v,t))
    (invalid : modeOf v = none) :
    configure ops h (.object src) (.object opts) = some (.typeError,t) := by
  rw [read_mode read,select,invalid]

theorem ordinary_mode (read : Get ops.call h opts modeKey (.object opts) h.nodes.length (.normal v,t))
    (mode : modeOf v = some m) (simple : m ≠ .longest) :
    configure ops h (.object src) (.object opts) = some (.normal ⟨src,m,none⟩,t) := by
  rw [read_mode read,select,mode]
  cases m with
  | longest => exact False.elim (simple rfl)
  | _ => rfl

theorem longest_mode (read : Get ops.call h opts modeKey (.object opts) h.nodes.length (.normal v,t))
    (mode : modeOf v = some .longest)
    (pad : Get ops.call t opts paddingKey (.object opts) t.nodes.length (.normal p,u)) :
    configure ops h (.object src) (.object opts) = some (padding src u p) := by
  rw [read_mode read,select,mode,property,get_iff.mp pad]
  rfl

end JsProof.Objects.Iteration.Zip
