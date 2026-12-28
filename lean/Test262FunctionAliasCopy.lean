import Test262FunctionAliasObject

/-!
Copying primitive arguments cannot update the caller's bindings. Track whether global writes target declarations or create configurable properties in sloppy code. The corresponding strict unresolved write is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionAlias
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open FunctionNew (ordinary base dataAt Form)
open Values (Text)
open FunctionReturn (World State Frame enter Env setup putAt readAt create initial)

namespace Copy

def text (s : Text) : V := .primitive (.text s)

/-- Both formals are fresh cells in the new activation. There is no
reference from either cell to the caller's variable environment. -/
def update (strict : Bool) (x : V) (y suffix : Text) (outer : Env) : Option Frame := do
  let f := enter strict ["arg1","arg2"] [x,text y] outer
  let next ← LexicalInit.plusOne (← f.get "arg1")
  let g := f.assign "arg1" next
  let .primitive (.text s) ← g.get "arg2" | none
  pure (g.assign "arg2" (text (s ++ suffix)))

def changed (strict : Bool) (x next : V) (y suffix : Text) (outer : Env) :=
  let f := enter strict ["arg1","arg2"] [x,text y] outer
  (f.assign "arg1" next).assign "arg2" (text (y ++ suffix))

theorem local_only {x next : V} (inc : LexicalInit.plusOne x = some next)
    (strict y suffix outer) :
    let g := changed strict x next y suffix outer
    update strict x y suffix outer = some g ∧ g.captured = outer ∧
    g.get "arg1" = some next ∧ g.get "arg2" = some (text (y ++ suffix)) ∧
    g.argument 0 = (if strict then x else next) ∧
    g.argument 1 = (if strict then text y else text (y ++ suffix)) := by
  let f := enter strict ["arg1","arg2"] [x,text y] outer
  refine ⟨?_,rfl,rfl,rfl,?_,?_⟩
  · exact repack (show f.get "arg1" = some x from rfl)
      (repack inc (repack (show (f.assign "arg1" next).get "arg2" = some (text y) from rfl) rfl))
  · cases strict <;> rfl
  · cases strict <;> rfl

theorem two : LexicalInit.plusOne (num 2) = some (num 3) := by kernel_rfl

def first : String := "__func"

def createGlobal (o : Object) (k : String) (x : V) :=
  o.put (key k) (.data x true true false)

def declared (fixed : Bool) (form : Form) :=
  let o := createGlobal (createGlobal {} "x" .undef) "a" .undef
  let t := if fixed then createGlobal (createGlobal o "y" .undef) "b" .undef else o
  match form with
  | .declaration => createGlobal t first (.object 5)
  | .expression => if fixed then createGlobal t first .undef else t

def set (strict : Bool) (o : Object) (k : String) (x : V) : Option Object := do
  let p := key k
  if strict && (o.own p).isNone then none
  let d ← o.replacement p x
  pure (o.put p d)

def setupGlobals (fixed : Bool) (form : Form) (strict : Bool) (a b : Text) : Option Object := do
  let o := declared fixed form
  let o ← if form = .declaration then pure o else set strict o first (.object 5)
  let o ← set strict o "x" (num 1)
  let o ← set strict o "y" (num 2)
  let o ← set strict o "a" (text a)
  set strict o "b" (text b)

def get (o : Object) (k : String) : Option V := do
  let .data x .. ← o.own (key k) | none
  pure x

def run (fixed : Bool) (form : Form) (strict : Bool) (a b suffix : Text) : Option (List V) := do
  let o ← setupGlobals fixed form strict a b
  let .object 5 ← get o first | none
  let x ← get o "x"
  let y ← get o "y"
  let .primitive (.text av) ← get o "a" | none
  let .primitive (.text bv) ← get o "b" | none
  let caller := [("x",x),("y",y),("a",text av),("b",text bv)]
  let f ← update strict x av suffix caller
  let g ← update strict y bv suffix f.captured
  pure [← FunctionReturn.fetch "x" g.captured,← FunctionReturn.fetch "y" g.captured,
        ← FunctionReturn.fetch "a" g.captured,← FunctionReturn.fetch "b" g.captured]

theorem missing (form a b) : setupGlobals false form true a b = none := by
  cases form <;> rfl

theorem descriptors {fixed strict} (allowed : fixed = true ∨ strict = false) (form a b) :
    ∃ o, setupGlobals fixed form strict a b = some o ∧
    o.own (key first) = some (.data (.object 5) true true (!fixed && form == .expression)) ∧
    o.own (key "x") = some (.data (num 1) true true false) ∧
    o.own (key "a") = some (.data (text a) true true false) ∧
    o.own (key "y") = some (.data (num 2) true true (!fixed)) ∧
    o.own (key "b") = some (.data (text b) true true (!fixed)) := by
  rcases allowed with rfl|rfl
  · cases strict <;> cases form <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · cases fixed <;> cases form <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem both {fixed strict} (allowed : fixed = true ∨ strict = false) (form a b suffix) :
    run fixed form strict a b suffix = some [num 1,num 2,text a,text b] := by
  obtain ⟨o,made,found,hx,ha,hy,hb⟩ := descriptors allowed form a b
  have read {x d w e c} (h : o.own (key x) = some (.data d w e c)) : get o x = some d :=
    repack h rfl
  let outer := [("x",num 1),("y",num 2),("a",text a),("b",text b)]
  have one := (local_only LexicalInit.one_plus strict a suffix outer).1
  have twoSteps := (local_only two strict b suffix outer).1
  exact repack made (repack (read found) (repack (read hx) (repack (read hy)
    (repack (read ha) (repack (read hb) (repack one (repack twoSteps rfl)))))))
end Copy

end JsProof.Test262.FunctionAlias
