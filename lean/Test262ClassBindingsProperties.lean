import Test262ClassBindingsBoot
import Test262PrivateScopeResolve

/-!
Property reads are projections of own data descriptor lookups. The
constructor, prototype and selected inherited home object are distinct.
Private names resolve in the class environment independently of checking
the actual receiver and the fields initialized so far.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBindings
open Values Objects

def units (x : String) : Text := (bytes x).map Char.toNat
def property (k : String) := Key.string (units k)

def noCall : Calls Unit := fun _ _ _ h => (.typeError,h)

def image (i : ObjectId) (k : String) (v : Objects.Value) (w e c : Bool) : Heap Unit :=
  let obj := ({} : Object).put (property k) (.data v w e c)
  ⟨List.replicate i ({} : Object) ++ [obj],()⟩

def DataRead (base receiver : ObjectId) (k : String) (v : Objects.Value) (w e c : Bool) : Prop :=
  let h := image base k v w e c
  Get noCall h base (property k) (.object receiver) 1 (.normal v,h)

theorem data_read (base receiver : ObjectId) (k : String) (v : Objects.Value) (w e c : Bool) :
    DataRead base receiver k v w e c := by
  let obj := ({} : Object).put (property k) (.data v w e c)
  have found : (image base k v w e c).node base = some obj := by
    let h : Heap Unit := ⟨List.replicate base ({} : Object),()⟩
    have installed := h.node_allocate obj
    change (image base k v w e c).node (List.replicate base ({} : Object)).length =
      some obj at installed
    rw [List.length_replicate] at installed
    exact installed
  exact ⟨_,.own found (Object.own_put ..),.data⟩

def NameRead (f : Form) : Prop :=
  DataRead 0 0 "name" (.primitive (.text (units f.display))) false false true

theorem name_read (f : Form) : NameRead f := data_read ..

def SuperRead (k : String) (v : Datum) : Prop := DataRead 2 0 k (.primitive v) true true true

def inherited (s : State) (k : String) : Option Datum := do
  let (key,value) ← s.inherited
  if k = key then return value
  none

theorem inherited_own {s k v} (ok : inherited s k = some v) :
    s.inherited = some (k,v) ∧ SuperRead k v := by
  rw [inherited] at ok
  obtain ⟨⟨x,v⟩,hit,ok⟩ := Defaults.splitBind ok
  change (if k = x then some v else none) = _ at ok
  split at ok
  · rename_i same
    cases same
    cases ok
    exact ⟨hit,data_read ..⟩
  · cases ok

def Definition.privateEnv (d : Definition) : Classes.PrivateScope.Scope :=
  let entries := d.members.filterMap fun m =>
    match m with
    | .hidden k v => some (Classes.PrivateScope.Entry.mk true k (.hidden (.field v)))
    | _ => none
  ⟨0,entries⟩

def hidden (d : Definition) (s : State) (owner : V) (k : String) : Option Datum := do
  let .constructor := owner | none
  let binding ← Classes.PrivateScope.resolve k [d.privateEnv]
  if binding.owner = 0 then Defaults.lookup k s.secrets else none

theorem hidden_read {d s owner k v} (ok : hidden d s owner k = some v) :
    owner = .constructor ∧ Defaults.lookup k s.secrets = some v ∧
    ∃ binding, Classes.PrivateScope.Resolves k [d.privateEnv] binding ∧ binding.owner = 0 := by
  cases owner <;> try cases ok
  rw [hidden] at ok
  obtain ⟨entry,found,ok⟩ := Defaults.splitBind ok
  split at ok
  · rename_i name
    exact ⟨rfl,ok,entry,Classes.PrivateScope.resolves_iff.mp found,name⟩
  · cases ok
end JsProof.Test262.ClassBindings
