import Cateye

namespace Demos.InventoryLens

@[viz_label "\\mathrm{Quantity}"]
structure Quantity where
  units : Nat

@[viz_label "\\mathrm{Stock}"]
structure Stock where
  quantity : Quantity
  sku : Nat
  reserved : Nat

@[viz_label "\\mathrm{quantity}"]
def quantity (s : Stock) : Quantity := s.quantity
@[viz_label "\\mathrm{setQuantity}"]
def setQuantity (p : Stock × Quantity) : Stock := { p.1 with quantity := p.2 }

theorem quantityLens : Cateye.IsLens Stock Quantity quantity setQuantity where
  get_put _ _ := rfl
  put_get s := by cases s; rfl
  put_put _ _ _ := rfl

@[viz_label "\\mathrm{Delivery}"]
structure Delivery where
  stock : Stock
  arrived : Quantity

@[viz_label "\\mathrm{receive}"]
def receive (d : Delivery) : Stock :=
  setQuantity (d.stock, ⟨(quantity d.stock).units + d.arrived.units⟩)

@[viz_label "\\mathrm{Dispatch}"]
structure Dispatch where
  sku : Nat
  available : Nat

@[viz_label "\\mathrm{dispatch}"]
def dispatch (s : Stock) : Dispatch := ⟨s.sku, s.quantity.units - s.reserved⟩

@[viz_label "\\mathrm{preservesSku}"]
theorem receive_preserves_sku (d : Delivery) : (receive d).sku = d.stock.sku := rfl
@[viz_label "\\mathrm{preservesReservations}"]
theorem receive_preserves_reservations (d : Delivery) : (receive d).reserved = d.stock.reserved := rfl

end Demos.InventoryLens
