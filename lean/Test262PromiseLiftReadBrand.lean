import Test262PromiseLiftReadSend

/-!
Deleting an inherited constructor does not erase its prototype. A separate source path changes Promise's species temporarily and must include a matching finally restoration. An attempted call of the absent static Promise.then is distinguished from Promise.prototype.then.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseLift.Read
open PromiseMethod (take message)

def speciesArgs := take [.lp,.word "Promise",.comma,.word "Symbol",.dot,.word "species"]

def descriptor (name : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "getOwnPropertyDescriptor"] (← beginVar name ts)
  take [.rp,.semi] (← speciesArgs t)

def getter (ts : Tokens) : Option File := do
  let t ← fresh "thisValue" (← descriptor "desc" ts)
  let t ← take [.word "desc",.dot,.word "get",.dot,.word "call",.lp,.word "thisValue",
    .rp,.comma,.word "thisValue"] (← same t)
  one {method := .speciesGetter,base := .plain,tests := [.speciesThis]} (← message t)

def invalidSpecies (ts : Tokens) : Option File := do
  let (e,t) ← throws ts
  let (.cleanup,t) ← call t | none
  let (n,t) ← numeral (← take [.lc,.word "constructor",.colon] t)
  let t ← take [.rc,.rp] t
  let t ← take [.rc,.comma] ((take [.semi] t).getD t)
  let (_,t) ← string t
  let t ← take [.rp] t
  one {method := .cleanup,base := .plain,ctor := .data (number n),tests := [.raises e]}
    ((take [.semi] t).getD t)

def both (ts : Tokens) := do
  let t ← callback (← take [.comma] ts)
  let t ← callback (← take [.rc,.comma] t)
  throwsEnd (← take [.rc] t)

def unbranded (ts : Tokens) : Option File := do
  let (e,t) ← throws ts
  let (.chain,t) ← call t | none
  let t ← take [.word "Promise",.dot,.word "prototype"] t
  one {method := .chain,base := .prototype,args := [.object initialArg,.object otherArg],tests := [.raises e]}
    (← both t)

def wrongBase (ts : Tokens) : Option File := do
  let (e,t) ← throws (← pendingVar "p" ts)
  let (x,t) ← parameter (← take [.word "p",.dot,.word "then",.dot,.word "call",.lp] t)
  one {method := .chain,base := .primitive x,args := [.object initialArg,.object otherArg],tests := [.raises e]}
    (← both t)

def absentStatic (ts : Tokens) : Option File := do
  let t ← take [.word "function",.word "ZeroArgConstructor",.lp,.rp,.lc,.rc] ts
  let t ← take [.word "new",.word "ZeroArgConstructor",.lp,.rp,.semi] (← beginVar "z" t)
  let (e,t) ← throws t
  let t ← take [.word "Promise",.dot,.word "then",.dot,.word "call",.lp,.word "z"] t
  one {method := .absentStatic,base := .plain,args := [.object initialArg,.object otherArg],tests := [.raises e]}
    (← both t)

def preempt (ts : Tokens) : Option File := do
  let t ← take [.lc,.word "get",.word "constructor",.lp,.rp,.lc] (← beginVar "object" ts)
  let (e,t) ← throws (← take [.rc,.rc,.semi] (← poison t))
  let (.chain,t) ← call t | none
  one {method := .chain,base := .plain,ctor := .accessor,tests := [.raises e]}
    (← throwsEnd (← take [.word "object"] t))

def chain (name : String) := take [.word name,.dot,.word "then",.lp]

def wrongConstructor (ts : Tokens) : Option File := do
  let t ← pendingVar "p" ts
  let (x,t) ← parameter (← take [.word "p",.dot,.word "constructor",.eq] t)
  let (e,t) ← throws (← take [.semi] t)
  one {method := .chain,base := .pending,ctor := .data x,tests := [.raises e]}
    (← throwsEnd (← chain "p" t))

def inherited (ts : Tokens) : Option File := do
  let t ← pendingVar "p1" ts
  let t ← take [.word "delete",.word "p1",.dot,.word "constructor",.semi] t
  let t ← take [.rp,.semi] (← chain "p1" (← beginVar "p2" t))
  let t ← take [.word "assert",.lp,.word "p2",.word "instanceof",.word "Promise"] t
  one {method := .chain,base := .pending,ctor := .deleted,tests := [.resultOf native]} (← message t)

def throwingCallback (ts : Tokens) := do
  take [.rc] (← poison (← callback ts))

def failedRead (ts : Tokens) : Option File := do
  let (s,t) ← string (← take [.word "Promise",.dot,.word "resolve",.lp] (← beginVar "p" ts))
  let t ← take [.rp,.semi,.word "Object",.dot,.word "defineProperty",.lp,.word "p",.comma,
    .str (chars "constructor"),.comma,.lc,.word "get",.colon] t
  let (e,t) ← throws (← take [.rc,.rp,.semi] (← throwingCallback t))
  let t ← throwingCallback (← chain "p" t)
  let t ← throwingCallback (← take [.comma] t)
  let p : Trial := {method := .chain,base := .fulfilled (.text s),ctor := .accessor,
                    args := [.object initialArg,.object otherArg],tests := [.raises e]}
  one p (← throwsEnd t)

def changeSpecies (ts : Tokens) := do
  take [.comma] (← speciesArgs (← take [.word "Object",.dot,.word "defineProperty"] ts))

def failedConstruction (ts : Tokens) : Option File := do
  let t ← take [.semi] (← throwingCallback (← beginVar "BadCtor" ts))
  let t ← changeSpecies (← descriptor "originalSpecies" t)
  let t ← take [.lc,.word "value",.colon,.word "BadCtor",.rc,.rp,.semi,.word "try",.lc] t
  let t ← take [.word "new",.word "Promise",.lp,.word "function",.lp,.word "resolve",.rp,.lc,
    .word "resolve",.lp,.rp,.semi,.rc,.rp,.semi] (← beginVar "p" t)
  let (e,t) ← throws t
  let t ← take [.rc,.word "finally",.lc] (← throwsEnd (← chain "p" t))
  one {method := .chain,base := .fulfilled .undef,ctor := .replace,tests := [.raises e]}
    (← take [.word "originalSpecies",.rp,.semi,.rc] (← changeSpecies t))

def instanceCheck (name : String) (ts : Tokens) := do
  message (← take [.word "assert",.lp,.word name,.word "instanceof",.word "SpeciesConstructor"] ts)

def constructed (ts : Tokens) : Option File := do
  let t ← setVar "callCount" (.number 0) ts
  let t ← take [.word "var",.word "thisValue",.comma,.word "firstArg",.comma,.word "argLength",.comma,
    .word "getCapabilitiesExecutor",.semi] t
  let t ← take [.rc,.semi] (← callback (← beginVar "executor" t))
  let t ← beginVar "SpeciesConstructor" (← pendingVar "p1" t)
  let t ← take [.word "class",.word "extends",.word "Promise",.lc,.word "constructor",.lp,
    .word "a",.rp,.lc,.word "super",.lp,.word "a",.rp,.semi] t
  let t ← take [.word "callCount",.addEq,.number 1,.semi,.word "thisValue",.eq,.word "this",.semi,
    .word "getCapabilitiesExecutor",.eq,.word "a",.semi] t
  let t ← take [.word "argLength",.eq,.word "arguments",.dot,.word "length",.semi,.rc,.rc,.semi,
    .word "var",.word "p2",.semi] t
  let t ← callback (← take [.word "p1",.dot,.word "constructor",.eq] t)
  let t ← take [.rc,.semi,.word "p1",.dot,.word "constructor",.lb,.word "Symbol",.dot,.word "species",
    .rb,.eq,.word "SpeciesConstructor",.semi,.word "p2",.eq] t
  let (n,t) ← calls "callCount" (← take [.rp,.semi] (← chain "p1" t))
  let (argc,t) ← calls "argLength" (← instanceCheck "thisValue" t)
  let (ty,t) ← string (← take [.word "typeof",.word "getCapabilitiesExecutor",.comma] (← same t))
  let (arity,t) ← numeral (← take [.word "getCapabilitiesExecutor",.dot,.word "length",.comma]
    (← same (← message t)))
  let tests := [Check.called n,.thisOf subclass,.count argc,.constructorType ty,
    .constructorArity arity,.resultOf subclass]
  one {method := .chain,base := .pending,ctor := .custom,tests} (← instanceCheck "p2" (← message t))

end JsProof.Test262.PromiseLift.Read
