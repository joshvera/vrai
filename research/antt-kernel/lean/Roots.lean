import PaxosFlat
namespace PaxosFlat
def expect (r : Option Nat) (n : Nat) : Bool := match r with | some k => k == n | none => false
def isNone (r : Option Nat) : Bool := match r with | some _ => false | none => true
def q1 : Bool := expect (check oneAcceptor) 25
def q2 : Bool := expect (check c2) 81
def q3 : Bool := expect (check c3) 145
def q3b : Bool := expect (check c3b) 1501
def q4 : Bool := expect (check threeAcceptors) 3921
def q5 : Bool := expect (check threeBallots) 185369
def qBroken : Bool := isNone (check broken)
end PaxosFlat
