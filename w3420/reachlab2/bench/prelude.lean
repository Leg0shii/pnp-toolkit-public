def pA (l : List Nat) (k : Nat) : Bool := Nat.beq (tw' (mapW' l) 0 0) 1
def pB (l : List Nat) (k : Nat) : Bool := (fun as => (fun t => Nat.beq (twH (mapPH t as) 0 0) 1) (tw' as 0 0)) (mapW' l)
def pC (l : List Nat) (k : Nat) : Bool := (fun as => (fun t => (fun ps => (fun T2 => Nat.beq (lenI (ordF (confF T2 ps))) 99) (twH ps 0 0)) (mapPH t as)) (tw' as 0 0)) (mapW' l)
def pD (l : List Nat) (k : Nat) : Bool := (fun as => (fun t => (fun ps => (fun T2 => Nat.beq (lenI (confF T2 ps)) 99) (twH ps 0 0)) (mapPH t as)) (tw' as 0 0)) (mapW' l)
