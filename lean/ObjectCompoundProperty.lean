import ObjectCompoundOrder
import ObjectLineageErrors
import ObjectRules

/-!
Computed non-private references, ECMA-262 §§13.3.3, 6.2.5.5–6 and 13.15.2.
Evaluate both expressions before coercing the base. GetValue retains
the converted name. PutValue accepts a Key and cannot re-evaluate
the raw name. The receiver remains the original base.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Compound.Property
open Values

abbrev Raw := Value × Value
abbrev Location := Value × Key

structure Hooks (S : Type) where
  realm : Boxing.Realm S
  calls : Calls S
  toKey : Heap S → Value → Option (Outcome S Key)

abbrev Expression (S : Type) := Heap S → Option (Outcome S Value)
abbrev Operation (S : Type) := Heap S → Binary → Value → Value → Option (Outcome S Value)

variable {S : Type}

def resolve (base index : Expression S) (h : Heap S) : Option (Outcome S Raw) :=
  chain (base h) fun value t =>
    chain (index t) fun property u => some (.normal (value,property),u)

def key (hooks : Hooks S) (h : Heap S) : Value → Option (Outcome S Key)
  | .primitive (.text text) => some (.normal (.string text),h)
  | .symbol id => some (.normal (.symbol id),h)
  | v => hooks.toKey h v

def read (hooks : Hooks S) (h : Heap S) (raw : Raw) :
    Option (Outcome S (Location × Value)) :=
  chain (Lineage.coerce hooks.realm h raw.1) fun obj t =>
    chain (key hooks t raw.2) fun property u =>
      chain (get hooks.calls u obj property raw.1 u.nodes.length)
        fun old s => some (.normal ((raw.1,property),old),s)

def write (hooks : Hooks S) (strict : Bool) (h : Heap S) (ref : Location) (v : Value) :
    Option (Outcome S Unit) :=
  chain (Lineage.coerce hooks.realm h ref.1) fun obj t =>
    (set hooks.calls t obj ref.2 v ref.1 t.nodes.length).map (setResult strict)

def actions (hooks : Hooks S) (strict : Bool) (base index rhs : Expression S)
    (apply : Operation S) : Actions S Raw Location where
  resolve := resolve base index
  read := read hooks
  rhs h _ := rhs h
  apply := apply
  write := write hooks strict

def Resolved (base index : Expression S) (h : Heap S) : Outcome S Raw → Prop :=
  Flow (base h) fun value t =>
    Flow (index t) fun property u out => (.normal (value,property),u) = out

def Read (hooks : Hooks S) (h : Heap S) (raw : Raw) : Outcome S (Location × Value) → Prop :=
  Flow (Lineage.coerce hooks.realm h raw.1) fun obj t =>
    Flow (key hooks t raw.2) fun property u =>
      Flow (get hooks.calls u obj property raw.1 u.nodes.length)
        fun old s out => (.normal ((raw.1,property),old),s) = out

def Written (hooks : Hooks S) (strict : Bool) (h : Heap S) (ref : Location)
    (v : Value) : Outcome S Unit → Prop :=
  Flow (Lineage.coerce hooks.realm h ref.1) fun obj t out =>
    ∃ result, Set hooks.calls t obj ref.2 v ref.1 t.nodes.length result ∧
      setResult strict result = out

variable {hooks : Hooks S} {base index rhs : Expression S} {apply : Operation S}
  {h t u : Heap S} {raw : Raw} {ref : Location} {v left error : Value} {strict : Bool}
  {op : Operator}

theorem resolve_iff {out : Outcome S Raw} :
    resolve base index h = some out ↔ Resolved base index h out :=
  chain_iff fun _ _ _ => chain_iff fun _ _ _ => (Option.some.injEq _ _).to_iff

theorem read_iff {out : Outcome S (Location × Value)} :
    read hooks h raw = some out ↔ Read hooks h raw out :=
  chain_iff fun _ _ _ => chain_iff fun _ _ _ =>
    chain_iff fun _ _ _ => (Option.some.injEq _ _).to_iff

theorem write_iff {out : Outcome S Unit} :
    write hooks strict h ref v = some out ↔ Written hooks strict h ref v out := by
  apply chain_iff
  intro obj s result
  constructor
  · intro hit
    cases done : set hooks.calls s obj ref.2 v ref.1 s.nodes.length with
    | none => rw [done] at hit; cases hit
    | some w =>
      rw [done] at hit
      exact ⟨w,set_iff.mpr done,Option.some.inj hit⟩
  · rintro ⟨w,step,rfl⟩
    rw [set_iff.mp step]; rfl

theorem getter {old : Value}
    (ok : read hooks h raw = some (.normal (ref,old),t)) :
    ∃ obj x property y, Lineage.coerce hooks.realm h raw.1 = some (.normal obj,x) ∧
      key hooks x raw.2 = some (.normal property,y) ∧ ref = (raw.1,property) ∧
      Get hooks.calls y obj property raw.1 y.nodes.length (.normal old,t) := by
  cases read_iff.mp ok with
  | normal box next =>
    cases next with
    | normal convert rest =>
      cases rest with
      | normal got result =>
        cases result
        exact ⟨_,_,_,_,box,convert,rfl,get_iff.mpr got⟩

theorem key_before_null (got : base h = some (.normal left,t))
    (abrupt : index t = some (.throwValue error,u)) :
    run (actions hooks strict base index rhs apply) op h = some (.throwValue error,u) :=
  lhs_failed (resolve_iff.mpr (.normal got (.thrown abrupt)))

theorem null_before_conversion (got : base h = some (.normal left,t))
    (done : index t = some (.normal v,u)) (nullish : Lineage.Nullish left) :
    run (actions hooks strict base index rhs apply) op h = some (.typeError,u) := by
  apply read_failed (resolve_iff.mpr (.normal got (.normal done rfl)))
  apply read_iff.mpr
  rcases nullish with rfl | rfl <;> exact .failed rfl

theorem converted_before_rhs {obj : ObjectId} {s : Heap S}
    (got : base h = some (.normal left,t)) (done : index t = some (.normal v,u))
    (boxed : Lineage.coerce hooks.realm u left = some (.normal obj,s))
    (bad : key hooks s v = some (.throwValue error,t')) :
    run (actions hooks strict base index rhs apply) op h = some (.throwValue error,t') :=
  no_rhs_after_throw (resolve_iff.mpr (.normal got (.normal done rfl)))
    (read_iff.mpr (.normal boxed (.thrown bad)))

theorem same_reference {b : Binary} {value : Value}
    (ok : Executes (actions hooks strict base index rhs apply) (.binary b) h
      (.normal value,t)) :
    ∃ initial x rawName y obj boxed property keyed old afterGet right afterRight afterOp,
      base h = some (.normal initial,x) ∧ index x = some (.normal rawName,y) ∧
      Lineage.coerce hooks.realm y initial = some (.normal obj,boxed) ∧
      key hooks boxed rawName = some (.normal property,keyed) ∧
      Get hooks.calls keyed obj property initial keyed.nodes.length (.normal old,afterGet) ∧
      rhs afterGet = some (.normal right,afterRight) ∧
      apply afterRight b old right = some (.normal value,afterOp) ∧
      Written hooks strict afterOp (initial,property) value (.normal (),t) := by
  obtain ⟨l,x,r,o,y,arg,z,w,got,get,right,applied,written⟩ := binary_success ok
  cases resolve_iff.mp got with
  | normal lhs next =>
    cases next with
    | normal eval done =>
      cases done
      obtain ⟨obj,boxed,property,keyed,box,converted,eq,read⟩ := getter get
      cases eq
      exact ⟨_,_,_,_,obj,boxed,property,keyed,o,y,arg,z,w,lhs,eval,box,
        converted,read,right,applied,write_iff.mp written⟩

end JsProof.Objects.Compound.Property
