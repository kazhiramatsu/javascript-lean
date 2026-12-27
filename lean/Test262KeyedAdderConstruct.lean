import Test262KeyedAdderCalls

/-!
Array evaluation precedes fresh receiver allocation. Emit reports even
for constructors inside assert.throws. A failed constructor can expose
its receiver through the logging wrapper. Preserve its internal table.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedAdder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Leaf Item Initial Source)
open KeyedConstructor (ErrorName)
open Keyed.Constructor (Context Origin End)
open ObjectBox (World)

def capture (s : State) (xs : List Item) : Option State := do
  guard s.input.isNone
  let (.iterable i n,t) ← KeyedTable.input s.env (.array xs) | none
  return {s with env := t,input := some (i,n)}

def input (s : State) : Feed → Option (Source × KeyedTable.State)
  | .direct arg => KeyedTable.input s.env arg
  | .captured => do
    let (i,n) ← s.input
    return (.iterable i n,s.env)

def source : Source → Option ObjectId
  | .iterable i _ => some i
  | _ => none

def budget : Source → Nat
  | .iterable _ n => 18 + 7*n
  | _ => 2

def initial (s : State) (t : KeyedTable.State) (src : Source) (w : World) : Memory :=
  ⟨w.nodes,⟨w.extra,t.symbols,s.hook,s.logs,src,none,0,0,0,[],none,false⟩⟩

def context := KeyedConstructor.context

def report (id : ObjectId) (out : End Engine) : Report :=
  let g := out.heap.extra
  ⟨out.phase,id,g.calls,g.index,g.table,g.pulls⟩

def save (s : State) (t : KeyedTable.State) (b : Brand) (id : ObjectId)
    (out : End Engine) : State :=
  let g := out.heap.extra
  let u := {t with heap := project out.heap,symbols := g.symbols}
  {s with env := u.save id b g.table,logs := g.logs,history := report id out::s.history}

def matchesError (s : State) (out : End Engine) (e : ErrorName) : Bool :=
  supports s e && match out.result with
    | .typeError => decide (e = .type)
    | .throwValue (.object id) => decide (out.heap.extra.thrown = some (id,e))
    | _ => false

def bind (s : State) (x : String) (v : V) : Option State := do
  guard (ObjectBox.lookup s.env.heap x).isNone
  return {s with env := KeyedTable.assign s.env .mutableVar x v}

def accept (s : State) (id : ObjectId) (out : End Engine) (name : Option String)
    (raises : Option ErrorName) : Option State := do
  guard (decide (out.heap.extra.poison = false))
  if let some e := raises then
    guard (name.isNone && matchesError s out e)
    return s
  guard (decide (out.result = .normal (.object id)))
  if let some x := name then bind s x (.object id) else return s

def construct (s : State) (b : Brand) (src : Feed) (name : Option String)
    (raises : Option ErrorName) : Option State := do
  let (arg,t) ← input s src
  let (id,w) ← KeyedTable.allocate t.heap arg.args (KeyedTable.ctor b)
  let ctx := context b id
  let out ← Keyed.Constructor.run ctx (hooks ctx) (budget arg)
    (initial s t arg w) (.start (source arg))
  accept (save s t b id out) id out name raises

def Constructed (s : State) (b : Brand) (src : Feed) (name : Option String)
    (raises : Option ErrorName) (z : State) :=
  ∃ arg t id w out,
    input s src = some (arg,t) ∧ KeyedTable.Allocated t.heap (KeyedTable.ctor b) id w ∧
    Keyed.Constructor.Runs (context b id) (hooks (context b id)) (initial s t arg w)
      (.start (source arg)) out ∧
    accept (save s t b id out) id out name raises = some z

variable {s z : State} {b : Brand} {src : Feed} {name : Option String} {raises : Option ErrorName}
  {id : ObjectId} {out : End Engine} {e : ErrorName}

theorem construct_sound (ok : construct s b src name raises = some z) :
    Constructed s b src name raises z := by
  obtain ⟨⟨_,_⟩,got,rest⟩ := unpack ok
  obtain ⟨⟨_,_⟩,allocated,rest⟩ := unpack rest
  obtain ⟨_,ran,ok⟩ := unpack rest
  exact ⟨_,_,_,_,_,got,KeyedTable.allocate_iff.mp allocated,Keyed.Constructor.run_sound ran,ok⟩

theorem no_poison (ok : accept s id out name raises = some z) : out.heap.extra.poison = false := by
  obtain ⟨_,good,_⟩ := unpack ok
  exact of_decide_eq_true (guarded good)

theorem matched (ok : accept s id out name (some e) = some z) :
    name = none ∧ matchesError s out e = true ∧ z = s := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨_,both,done⟩ := unpack rest
  cases done
  obtain ⟨free,eq⟩ := Bool.and_eq_true_iff.mp (guarded both)
  exact ⟨Option.isNone_iff_eq_none.mp free,eq,rfl⟩

theorem normal (ok : accept s id out name none = some z) :
    out.result = .normal (.object id) := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨_,valid,_⟩ := unpack rest
  exact of_decide_eq_true (guarded valid)

theorem no_iterator (t : KeyedTable.State) (s : State) (b : Brand)
    (arg : Source) (id : ObjectId) (w : World) (empty : source arg = none) :
    Keyed.Constructor.Runs (context b id) (hooks (context b id)) (initial s t arg w)
      (.start (source arg)) ⟨.complete,.normal (.object id),initial s t arg w⟩ := by
  rw [empty]
  exact Keyed.Constructor.noSource _ _ _
end JsProof.Test262.KeyedAdder
