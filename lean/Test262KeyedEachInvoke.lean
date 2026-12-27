import Test262KeyedEachBody

/-!
Evaluation resolves the method, evaluates the callback and optional
thisArg, checks the internal slot and then tests callability. The only
non-callable expressions admitted here have known inert constructors.
A bad callback therefore throws even for an empty collection.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry)

structure Method where
  owner : ObjectId
  kind : Brand

def locate (s : State) (x : String) : Option Method := do
  let i ← KeyedTable.bound s.store x
  let table ← s.store.table i
  guard (decide (table.kind.weak = false))
  KeyedTable.verifyRead s.heap i (key "forEach") (.object (method table.kind))
  return ⟨i,table.kind⟩

def Located (s : State) (x : String) (m : Method) :=
  s.get x = some (.object m.owner) ∧
  (∃ xs, s.store.table m.owner = some ⟨m.kind,xs⟩) ∧ m.kind.weak = false ∧
  ClassBoxed.Data s.heap m.owner (key "forEach") (.object (method m.kind))

def inert : Leaf → Bool
  | .literal .. | .blank | .emptyArray | .symbol .. | .intern .. | .wellKnown .. => true
  | _ => false

def argument (s : State) : Callback → Option (Option Closure × State)
  | .named => do return (some (← s.fn),s)
  | .inlineFn f => some (some f,s)
  | .noncallable v => do
    guard (inert v)
    let (_,t) ← KeyedTable.value s.store v
    return (none,s.update t)

def thisArg (s : State) : Option String → Option V
  | none => some .undef
  | some x => s.get x

abbrev History := Keyed.History State Fault

def read (site : Site) (s : State) := s.read site.owner site.brand

def budget := 64

def dispatch (strict : Bool) (s : State) (m : Method) (v : V) :
    Option Closure → Option History
  | none => some ⟨[],some .typeError,s⟩
  | some f =>
    let site : Site := ⟨strict,m.owner,m.kind,f,v⟩
    Keyed.walk (read site) (action site) s 0 budget

def Dispatched (strict : Bool) (s : State) (m : Method) (v : V) (r : History) :
    Option Closure → Prop
  | none => r = ⟨[],some .typeError,s⟩
  | some f =>
    let site : Site := ⟨strict,m.owner,m.kind,f,v⟩
    Keyed.ForEach (read site) (action site) s 0 r ∧ r.cost ≤ budget

def invoke (strict : Bool) (s : State) (c : Call) : Option History := do
  let m ← locate s c.owner
  let (fn,t) ← argument s c.callback
  let v ← thisArg t c.receiver
  let _ ← t.read m.owner m.kind
  dispatch strict t m v fn

def Invoked (strict : Bool) (s : State) (c : Call) (r : History) :=
  ∃ m fn t v xs, Located s c.owner m ∧ argument s c.callback = some (fn,t) ∧
    thisArg t c.receiver = some v ∧ t.read m.owner m.kind = some xs ∧
    Dispatched strict t m v r fn

variable {s t : State} {strict : Bool} {x : String} {m : Method} {v : V} {fn : Option Closure}
  {r : History} {c : Call}

theorem locate_iff : locate s x = some m ↔ Located s x m := by
  constructor
  · intro ok
    obtain ⟨_,bound,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,table,ok⟩ := unpack ok
    obtain ⟨_,strong,ok⟩ := unpack ok
    obtain ⟨_,read,done⟩ := unpack ok
    cases done
    exact ⟨KeyedTable.bound_iff.mp bound,⟨_,table⟩,of_decide_eq_true (guarded strong),
      KeyedTable.verify_iff.mp read⟩
  · rintro ⟨bound,⟨_,table⟩,strong,read⟩
    exact repack (KeyedTable.bound_iff.mpr bound) (repack table
      (repack (x := ()) (by dsimp only;rw [decide_eq_true strong];rfl)
        (repack (KeyedTable.verify_iff.mpr read) rfl)))

theorem dispatch_iff : dispatch strict s m v fn = some r ↔ Dispatched strict s m v r fn := by
  cases fn with
  | none => constructor <;> intro ok <;> cases ok <;> rfl
  | some _ => exact Keyed.walk_iff

theorem invoke_iff : invoke strict s c = some r ↔ Invoked strict s c r := by
  constructor
  · intro ok
    obtain ⟨_,found,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,arg,ok⟩ := unpack ok
    obtain ⟨_,self,ok⟩ := unpack ok
    obtain ⟨_,slot,ok⟩ := unpack ok
    exact ⟨_,_,_,_,_,locate_iff.mp found,arg,self,slot,dispatch_iff.mp ok⟩
  · rintro ⟨_,_,_,_,_,found,arg,self,slot,ok⟩
    exact repack (locate_iff.mpr found) (repack arg (repack self (repack slot (dispatch_iff.mpr ok))))

theorem Dispatched.abrupt {f : Closure} {err : Fault} (ok : Dispatched strict s m v r (some f))
    (failed : r.error = some err) :
    ∃ before e a, r.log = before ++ [e] ∧
      Called ⟨strict,m.owner,m.kind,f,v⟩ a e (some err) r.state := by
  obtain ⟨_,_,_,trace,last⟩ := Keyed.ForEach.last_error ok.1 failed
  exact ⟨_,_,_,trace,action_iff.mp last⟩

theorem noncallable {v : Leaf} (ok : argument s (.noncallable v) = some (fn,t)) :
    inert v = true ∧ fn = none := by
  obtain ⟨_,check,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,done⟩ := unpack ok
  cases done
  exact ⟨guarded check,rfl⟩

theorem Invoked.noncallable {v : Leaf} (bad : c.callback = .noncallable v)
    (ok : Invoked strict s c r) : r.log = [] ∧ r.error = some .typeError := by
  obtain ⟨_,_,_,_,_,_,arg,_,_,ran⟩ := ok
  rw [bad] at arg
  cases (KeyedEach.noncallable arg).2
  cases ran
  exact ⟨rfl,rfl⟩
end JsProof.Test262.KeyedEach
