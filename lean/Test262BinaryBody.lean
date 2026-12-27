import Test262BinaryRealm

/-!
Execution of a closed function body with an optional captured text
update. Only constructors whose body is empty are admitted for new.
Calls into the error-reporting harness in poison methods are outside
the evaluator, so accepting a program requires proving they are skipped.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)

abbrev Run := Option (Objects.Outcome State V)

def record (h : World) (id : ObjectId) (receiver : V) (args : List V) : World :=
  {h with extra := {h.extra with calls := ⟨id,receiver,args⟩ :: h.extra.calls}}

def appendTrace (h : World) (x : String) (s : Text) : Option World := do
  let .primitive (.text old) ← lookup h x | none
  return put h x (.primitive (.text (old ++ s)))

def beforeResult (h : World) : Option (String × Text) → Option World
  | none => some h
  | some (x,text) => appendTrace h x text

theorem writes (bound : lookup h x = some (.primitive (.text old))) (suffix : Text) :
    appendTrace h x suffix = some (put h x (.primitive (.text (old ++ suffix)))) := by
  rw [appendTrace,bound]
  rfl

theorem reads_back (h : World) (x : String) (v : V) : lookup (put h x v) x = some v := by
  change (match @decide (x = x) (String.decEq x x) with
    | true => some (x,v)
    | false => (h.extra.locals.find? fun p => p.1 == x)).map Prod.snd = _
  rw [@decide_eq_true (x = x) (String.decEq x x) rfl]
  rfl

def constructEmpty (h : World) (name : String) : Option (V × World) := do
  let .object fn ← lookup h name | none
  let some ⟨false,.emptyBody,none,_⟩ := findBody h fn | none
  let .object proto ← ObjectBox.read (project h) fn (key "prototype") | none
  let (i,t) := h.allocate {prototype := some proto}
  return (.object i,record t fn (.object i) [])

theorem constructor_call (bound : lookup h name = some (.object f))
    (empty : findBody h f = some ⟨false,.emptyBody,none,source⟩)
    (parent : ObjectBox.read (project h) f (key "prototype") = some (.object proto)) :
    constructEmpty h name =
      some (.object h.nodes.length,record (h.allocate {prototype := some proto}).2
        f (.object h.nodes.length) []) := by
  rw [constructEmpty,bound]
  dsimp only [Option.bind,Bind.bind]
  rw [empty]
  dsimp only
  rw [parent]
  rfl

def deliver (h : World) (receiver : V) : Delivery → Option (V × World)
  | .value v => some (v,h)
  | .emptyObject => some (makeObject h [])
  | .freshSymbol => some (freshSymbol h)
  | .receiver => some (receiver,h)
  | .boxed v => applyObject h .call v
  | .construct name => constructEmpty h name
  | .harnessError => none
  | .emptyBody => some (.undef,h)

def Closure.run (c : Closure) (receiver : V) (h : World) : Run := do
  let u ← beforeResult h c.update
  let (v,t) ← deliver u receiver c.result
  return (if c.throws then .throwValue v else .normal v,t)

theorem trace_throw (bound : lookup h x = some (.primitive (.text old))) :
    Closure.run ⟨true,.value v,some (x,more),source⟩ self h =
      some (.throwValue v,put h x (.primitive (.text (old ++ more)))) := by
  rw [Closure.run,beforeResult,writes bound]
  rfl

theorem skipped_poison (receiver : V) (h : World) :
    Closure.run ⟨true,.harnessError,none,none⟩ receiver h = none := rfl

end JsProof.Test262.BinaryScript
