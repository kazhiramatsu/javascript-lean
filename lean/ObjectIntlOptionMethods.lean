import ObjectIntlOptionData
import ObjectStringConversion

/-!
ECMA-262 §§7.1.1, 7.1.17. Three user conversions throw through
OrdinaryToPrimitive or the well-known symbol method. The conversion
table accepts only the original object receiver, exact method identity
and the right argument list. A primitive Symbol never invokes a method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Coercion
open Values (Text)

inductive Kind where
  | string | value | hook | symbol
  deriving Repr, Lean.ToExpr, DecidableEq

def Kind.valueAt (sym : SymbolId) : Kind → Value
  | .string => .object 7
  | .value => .object 8
  | .hook => .object 9
  | .symbol => .symbol sym

def textMethod : Object :=
  {prototype:=some 0,properties:=[(Conversion.toStringKey,.fresh (.object 10))]}
def fallback : Object :=
  {prototype:=some 0,properties:=[(Conversion.toStringKey,.fresh .undef),
    (Conversion.valueOfKey,.fresh (.object 11))]}
def exotic (id : SymbolId) : Object :=
  ({prototype:=some 0} : Object).put (.symbol id) (.fresh (.object 12))

abbrev Store := Heap Unit

def base (id : SymbolId) := realm ++ [textMethod,fallback,exotic id,{}, {}, {}]
def error : Object := {prototype:=some 2}
def throws (h : Store) : Outcome Unit Value :=
  (.throwValue (.object h.nodes.length),(h.allocate error).2)

def reject : Calls Unit := fun _ _ _ h => (.typeError,h)
def conversion : Conversion.Operations Unit where
  get h i k := get reject h i k (.object i) 2
  callable _ v := decide (v = .object 10 ∨ v = .object 11 ∨ v = .object 12)
  call h method self args :=
    if (method = .object 10 ∧ self = .object 7 ∧ args = []) ∨
       (method = .object 11 ∧ self = .object 8 ∧ args = []) ∨
       (method = .object 12 ∧ self = .object 9 ∧
        args = [Conversion.Exotic.argument (some .string)]) then some (throws h) else none

def ops (id : SymbolId) : Strings.Ops Unit where
  conversion := conversion
  toPrimitive := id
  codec := ⟨fun _ => none,fun _ => none,fun _ => none⟩
  isRegExp := fun _ _ => none

structure Layout (id : SymbolId) (h : Store) : Prop extends Frame h where
  textAt : h.node 7 = some textMethod
  valueAt : h.node 8 = some fallback
  hookAt : h.node 9 = some (exotic id)
  first : h.node 10 = some {}
  second : h.node 11 = some {}
  third : h.node 12 = some {}

variable {id : SymbolId} {h : Store}

theorem initial (id : SymbolId) (tail : List Object) : Layout id ⟨base id ++ tail,()⟩ :=
  ⟨frame _ (textMethod :: fallback :: exotic id :: {} :: {} :: {} :: tail),rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Layout.alloc (l : Layout id h) (o : Object) : Layout id (h.allocate o).2 :=
  ⟨l.toFrame.alloc _,Heap.allocate_preserves l.textAt _,Heap.allocate_preserves l.valueAt _,
    Heap.allocate_preserves l.hookAt _,Heap.allocate_preserves l.first _,
    Heap.allocate_preserves l.second _,Heap.allocate_preserves l.third _⟩

theorem Layout.replace (l : Layout id h) (o : Object) : Layout id (h.setNode 13 o) := by
  have kept : ∀ {i : ObjectId} {a}, i ≠ 13 → h.node i = some a → (h.setNode 13 o).node i = some a :=
    fun ne hit => (h.node_setNode_other ne o).trans hit
  refine ⟨⟨kept (by decide) l.quiet,kept (by decide) l.origin,?_,?_⟩,
    kept (by decide) l.textAt,kept (by decide) l.valueAt,kept (by decide) l.hookAt,
    kept (by decide) l.first,kept (by decide) l.second,kept (by decide) l.third⟩
  · intro x
    apply kept _ (l.ctor x)
    unfold Getter.errorCtor
    split <;> decide
  · intro x
    apply kept _ (l.parent x)
    unfold Getter.errorProto
    split <;> decide

theorem Layout.text (l : Layout id h) :
    Conversion.Exotic.FromObject conversion id h 7 (some .string) (throws h) := by
  have absent : Get reject h 7 (.symbol id) (.object 7) 2 (.normal .undef,h) :=
    ⟨none,.parent l.textAt rfl rfl (.missing l.quiet rfl rfl),.absent⟩
  have hit : Get reject h 7 Conversion.toStringKey (.object 7) 2 (.normal (.object 10),h) :=
    ⟨some ⟨7,.fresh (.object 10)⟩,.own l.textAt rfl,.data⟩
  exact .fallback (get_iff.mp absent) rfl
    (.thrown (.called (get_iff.mp hit) rfl (out:=throws h) rfl))

theorem Layout.value (l : Layout id h) :
    Conversion.Exotic.FromObject conversion id h 8 (some .string) (throws h) := by
  have absent : Get reject h 8 (.symbol id) (.object 8) 2 (.normal .undef,h) :=
    ⟨none,.parent l.valueAt rfl rfl (.missing l.quiet rfl rfl),.absent⟩
  have noncall : Get reject h 8 Conversion.toStringKey (.object 8) 2 (.normal .undef,h) :=
    ⟨some ⟨8,.fresh .undef⟩,.own l.valueAt rfl,.data⟩
  have hit : Get reject h 8 Conversion.valueOfKey (.object 8) 2 (.normal (.object 11),h) :=
    ⟨some ⟨8,.fresh (.object 11)⟩,.own l.valueAt rfl,.data⟩
  exact .fallback (get_iff.mp absent) rfl
    (.fallback (.skipped (get_iff.mp noncall) rfl) (.called (get_iff.mp hit) rfl (out:=throws h) rfl))

theorem Layout.hook (l : Layout id h) :
    Conversion.Exotic.FromObject conversion id h 9 (some .string) (throws h) := by
  have hit : Get reject h 9 (.symbol id) (.object 9) 2 (.normal (.object 12),h) :=
    ⟨some ⟨9,.fresh (.object 12)⟩,.own l.hookAt (Object.own_put ..),.data⟩
  exact .called (get_iff.mp hit) rfl rfl (out:=throws h) rfl

def final (h : Store) : Kind → Store
  | .symbol => h
  | _ => (h.allocate error).2

def result (h : Store) : Kind → Completion Text
  | .symbol => .typeError
  | _ => .throwValue (.object h.nodes.length)

theorem Layout.coerced (l : Layout id h) (sym : SymbolId) (k : Kind) :
    Strings.Coerced (ops id) h (Kind.valueAt sym k) .string (ops id).codec.asText
      (result h k,final h k) := by
  cases k with
  | string => exact .thrown l.text
  | value => exact .thrown l.value
  | hook => exact .thrown l.hook
  | symbol => exact .value (x:=.symbol sym) rfl rfl

end JsProof.Objects.Intl.Options.Coercion
